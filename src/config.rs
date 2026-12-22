//! The options that change how a program is verified.
//!
//! [`Config::load`] applies a TOML file to the defaults. The binaries then
//! apply environment and command-line overrides before passing the [`Config`]
//! to the pipeline. Library callers and tests control their own settings.
//!
//! What only *observes* a run (traces, dumps, logs, self-checks) is not here: it
//! stays a `HELIUM_*` environment variable, read where it is used.
//!
//! Every key is optional. `config.toml` at the root of the repository is a
//! template with all of them at their defaults.

use std::fmt;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

/// The file [`Config::load`] looks for in the current directory.
pub const FILE_NAME: &str = "helium.toml";

/// See the [module docs](self).
#[derive(Debug, Clone, Default, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields, default)]
pub struct Config {
    pub smt: SmtConfig,
    pub triggers: TriggerConfig,
    pub prover: ProverConfig,
    pub rewrite: RewriteConfig,
}

/// `[smt]`: the last rung of the prover.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields, default)]
pub struct SmtConfig {
    /// Whether a goal every e-graph tier failed on goes to the SMT solver. When
    /// off, the rung answers "not proven", so only the e-graph tiers decide.
    pub enabled: bool,
    /// The solver such a goal goes to.
    pub solver: SmtSolver,
    /// The solver's resource limit per check; a check that runs out is "not
    /// proven". `0` means no limit. The units are the solver's own, so left out
    /// it is [`SmtSolver::default_rlimit`]; read it with
    /// [`SmtConfig::rlimit`].
    pub rlimit: Option<u32>,
}

impl SmtConfig {
    /// The resource limit per check: the one given, else the solver's default.
    pub fn rlimit(&self) -> u32 {
        self.rlimit.unwrap_or(self.solver.default_rlimit())
    }
}

/// The SMT solvers Helium can use (`verify::smt` has one backend for each).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum SmtSolver {
    #[default]
    Z3,
    /// Only in a build with the Cargo feature `cvc5`.
    Cvc5,
}

impl SmtSolver {
    /// Whether this build has the solver's backend.
    pub fn is_available(self) -> bool {
        match self {
            SmtSolver::Z3 => true,
            SmtSolver::Cvc5 => cfg!(feature = "cvc5"),
        }
    }

    /// The resource limit per check when the config gives none.
    pub const fn default_rlimit(self) -> u32 {
        match self {
            // About 2 s on the benchmark suite.
            SmtSolver::Z3 => 1_500_000,
            // The least of the limits tried at which cvc5 loses none of the
            // proofs Z3 finds at its default on the test cases and benchmarks
            // (65k loses one). More only makes failing queries slower.
            SmtSolver::Cvc5 => 100_000,
        }
    }
}

impl fmt::Display for SmtSolver {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            SmtSolver::Z3 => "z3",
            SmtSolver::Cvc5 => "cvc5",
        })
    }
}

impl Default for SmtConfig {
    fn default() -> Self {
        SmtConfig {
            enabled: true,
            solver: SmtSolver::Z3,
            rlimit: None,
        }
    }
}

/// `[triggers]`: how quantifier triggers are lowered.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields, default)]
pub struct TriggerConfig {
    /// Whether a trigger term that is also an antecedent conjunct
    /// (`translate::pure_exp`) or a collection-axiom guard conjunct
    /// (`verify::builtin_axioms`) matches only where it is `true`, and one whose
    /// negation is an antecedent conjunct only where it is `false`. When off
    /// both are ordinary triggers, and the collection guards stay whole.
    pub antecedent_triggers: bool,
}

impl Default for TriggerConfig {
    fn default() -> Self {
        TriggerConfig {
            antecedent_triggers: true,
        }
    }
}

/// `[prover]`: the e-graph tiers.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields, default)]
pub struct ProverConfig {
    /// Treat injectivity of quantified permission receivers as a premise on
    /// inhale, as in Silicon's assumeInjectivityOnInhale mode. Exhales must
    /// still prove injectivity before using an inverse.
    pub assume_injectivity_on_inhale: bool,
    /// Whether a goal `c ==> e` may be proved by assuming `c` and proving `e`
    /// (`VerifyContext::prove_by_ite_decomposition`).
    pub ite_decompose: bool,
    /// Whether an arithmetic goal is tried by linear arithmetic over the
    /// comparisons the e-graph has decided (`verify::linear`): before saturation
    /// and, with `ite_decompose`, again before the SMT solver.
    pub linear: bool,
    /// Whether proven conditional goals are remembered in a set next to the
    /// e-graph rather than merged into its `true` class. Keeps the graph
    /// smaller, but a goal no longer propagates once its condition holds.
    pub oob_memo: bool,
}

impl Default for ProverConfig {
    fn default() -> Self {
        ProverConfig {
            assume_injectivity_on_inhale: false,
            ite_decompose: true,
            linear: true,
            oob_memo: false,
        }
    }
}

/// `[rewrite]`: the e-graph's rewrite rules.
#[derive(Debug, Clone, Default, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields, default)]
pub struct RewriteConfig {
    /// Static rules to leave out, by name, for ablation studies. Dropping a rule
    /// is incomplete, never unsound. The rules made per program (ADTs,
    /// quantifiers, function unfolding) cannot be dropped.
    pub drop_rules: Vec<String>,
}

/// Why a config could not be loaded.
#[derive(Debug)]
pub enum ConfigError {
    Io(PathBuf, std::io::Error),
    /// Not TOML, an unknown key, or a value of the wrong type or range.
    Parse(PathBuf, toml::de::Error),
    /// `smt.solver` names a solver this build was compiled without.
    SolverNotBuilt {
        path: PathBuf,
        solver: SmtSolver,
    },
    /// `rewrite.drop_rules` names a rule that is not a static rule.
    UnknownRule {
        path: PathBuf,
        name: String,
        known: Vec<String>,
    },
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ConfigError::Io(path, e) => write!(f, "cannot read {}: {e}", path.display()),
            ConfigError::Parse(path, e) => write!(f, "{}: {e}", path.display()),
            ConfigError::SolverNotBuilt { path, solver } => write!(
                f,
                "{}: smt.solver: this build has no {solver}; rebuild with `--features {solver}`",
                path.display()
            ),
            ConfigError::UnknownRule { path, name, known } => write!(
                f,
                "{}: rewrite.drop_rules: no rule `{name}` (rules: {})",
                path.display(),
                known.join(", ")
            ),
        }
    }
}

impl std::error::Error for ConfigError {}

impl Config {
    /// The config before overrides and its source file. Use `explicit`
    /// (`--config`) if given, else [`FILE_NAME`] in the current directory if
    /// there is one, else the defaults (and `None`).
    pub fn load(explicit: Option<&Path>) -> Result<(Config, Option<PathBuf>), ConfigError> {
        let path = match explicit {
            Some(path) => path,
            None => {
                let path = Path::new(FILE_NAME);
                match path.try_exists() {
                    Ok(true) => path,
                    Ok(false) => return Ok((Config::default(), None)),
                    Err(e) => return Err(ConfigError::Io(path.to_path_buf(), e)),
                }
            }
        };
        let text =
            std::fs::read_to_string(path).map_err(|e| ConfigError::Io(path.to_path_buf(), e))?;
        Ok((Config::parse(&text, path)?, Some(path.to_path_buf())))
    }

    /// Parse the text of a config file; `path` only labels errors.
    fn parse(text: &str, path: &Path) -> Result<Config, ConfigError> {
        let config: Config =
            toml::from_str(text).map_err(|e| ConfigError::Parse(path.to_path_buf(), e))?;
        config.validate(path)
    }

    /// Check what deserialization cannot: that this build has the solver, and
    /// the rule names. The source labels diagnostics.
    pub fn validate(self, source: &Path) -> Result<Self, ConfigError> {
        if !self.smt.solver.is_available() {
            return Err(ConfigError::SolverNotBuilt {
                path: source.to_path_buf(),
                solver: self.smt.solver,
            });
        }
        if !self.rewrite.drop_rules.is_empty() {
            let known = crate::verify::static_rule_names();
            if let Some(name) = self
                .rewrite
                .drop_rules
                .iter()
                .find(|name| !known.contains(*name))
            {
                return Err(ConfigError::UnknownRule {
                    path: source.to_path_buf(),
                    name: name.clone(),
                    known,
                });
            }
        }
        Ok(self)
    }

    /// Every key with a value, as TOML. Unlike the serialized defaults this has
    /// `smt.rlimit`, which is unset by default and which TOML then leaves out.
    pub fn every_key() -> toml::Table {
        let mut config = Config::default();
        config.smt.rlimit = Some(config.smt.rlimit());
        toml::Table::try_from(config).expect("Config serializes to TOML")
    }

    /// The defaults with the SMT rung off: what the e-graph tiers prove on their
    /// own.
    pub fn without_smt() -> Config {
        Config {
            smt: SmtConfig {
                enabled: false,
                ..SmtConfig::default()
            },
            ..Config::default()
        }
    }

    /// The settings the case suite verifies the file at `path` with: the
    /// defaults, with the SMT rung off if the case has a `// suite: no-z3`
    /// line. Such a case records what the e-graph tiers decide on their own,
    /// so Z3 cannot mask a change to them. A file that cannot be read gets
    /// the defaults, and verifying it reports the error.
    pub fn for_suite(path: &Path) -> Config {
        let no_z3 = std::fs::read_to_string(path)
            .is_ok_and(|source| source.lines().any(|line| line.trim() == "// suite: no-z3"));
        if no_z3 {
            Config::without_smt()
        } else {
            Config::default()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(text: &str) -> Result<Config, ConfigError> {
        Config::parse(text, Path::new("test.toml"))
    }

    #[test]
    fn missing_keys_keep_their_defaults() {
        assert_eq!(parse("").unwrap(), Config::default());
        let config = parse("[smt]\nenabled = false\n").unwrap();
        assert_eq!(config, Config::without_smt());
        assert_eq!(config.smt.rlimit(), 1_500_000);
    }

    #[test]
    fn every_key_is_read() {
        let config = parse(
            "[smt]\nenabled = false\nsolver = \"z3\"\nrlimit = 7\n\
             [triggers]\nantecedent_triggers = false\n\
             [prover]\nassume_injectivity_on_inhale = true\nite_decompose = false\nlinear = false\noob_memo = true\n\
             [rewrite]\ndrop_rules = [\"contra-congruence\"]\n",
        )
        .unwrap();
        let want = Config {
            smt: SmtConfig {
                enabled: false,
                solver: SmtSolver::Z3,
                rlimit: Some(7),
            },
            triggers: TriggerConfig {
                antecedent_triggers: false,
            },
            prover: ProverConfig {
                assume_injectivity_on_inhale: true,
                ite_decompose: false,
                linear: false,
                oob_memo: true,
            },
            rewrite: RewriteConfig {
                drop_rules: vec!["contra-congruence".into()],
            },
        };
        assert_eq!(config, want);
    }

    /// A typo must not silently run with the defaults.
    #[test]
    fn mistakes_are_errors() {
        for text in [
            "[smt]\nenable = false",
            "[z3]\nenabled = false",
            "[smt]\nrlimit = \"many\"",
            "[smt]\nrlimit = -1",
            "[smt]\nrlimit = 5000000000",
            "[smt]\nenabled = 0",
            "[smt]\nsolver = \"z4\"",
        ] {
            assert!(
                matches!(parse(text), Err(ConfigError::Parse(..))),
                "{text:?}"
            );
        }
        assert!(matches!(
            parse("[rewrite]\ndrop_rules = [\"no-such-rule\"]"),
            Err(ConfigError::UnknownRule { name, .. }) if name == "no-such-rule"
        ));
    }

    #[test]
    fn the_default_rlimit_follows_the_solver() {
        let smt = |solver, rlimit| SmtConfig {
            solver,
            rlimit,
            ..SmtConfig::default()
        };
        assert_eq!(smt(SmtSolver::Z3, None).rlimit(), 1_500_000);
        assert_eq!(smt(SmtSolver::Cvc5, None).rlimit(), 100_000);
        assert_eq!(smt(SmtSolver::Cvc5, Some(7)).rlimit(), 7);
        assert_eq!(smt(SmtSolver::Cvc5, Some(0)).rlimit(), 0);
    }

    /// Asking for a solver the build lacks must not silently run another one.
    #[test]
    fn cvc5_needs_its_feature() {
        let parsed = parse("[smt]\nsolver = \"cvc5\"");
        if cfg!(feature = "cvc5") {
            assert_eq!(parsed.unwrap().smt.solver, SmtSolver::Cvc5);
        } else {
            assert!(matches!(
                parsed,
                Err(ConfigError::SolverNotBuilt {
                    solver: SmtSolver::Cvc5,
                    ..
                })
            ));
        }
    }

    #[test]
    fn an_explicit_file_must_exist() {
        let missing = Path::new("no/such/helium.toml");
        assert!(matches!(
            Config::load(Some(missing)),
            Err(ConfigError::Io(..))
        ));
    }

    /// `config.toml` has every key, each at its real default. `smt.rlimit` is
    /// commented out, since its default depends on the solver.
    #[test]
    fn the_template_is_complete_and_current() {
        let template = include_str!("../config.toml");
        assert_eq!(
            template.parse::<toml::Table>().unwrap(),
            toml::Table::try_from(Config::default()).unwrap()
        );
        assert_eq!(parse(template).unwrap(), Config::default());
        for solver in [SmtSolver::Z3, SmtSolver::Cvc5] {
            let line = format!("# rlimit = {}  # {solver}", solver.default_rlimit());
            assert!(template.lines().any(|l| l == line), "no line `{line}`");
        }
    }
}
