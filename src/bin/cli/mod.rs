//! Configuration shared by the verify and translate commands.
use helium::Config;
use std::path::{Path, PathBuf};

#[derive(clap::Args)]
pub struct Settings {
    /// Read settings from this file instead of helium.toml.
    #[arg(long)]
    config: Option<PathBuf>,
    /// Override a setting with a TOML assignment. May be repeated.
    #[arg(short = 'H', value_name = "section.key=value")]
    overrides: Vec<String>,
}

impl Settings {
    pub fn load(&self) -> Result<(Config, Option<PathBuf>, Vec<String>), String> {
        let (config, path) = Config::load(self.config.as_deref()).map_err(|e| e.to_string())?;
        let mut settings = toml::Table::try_from(config).expect("Config serializes to TOML");
        let mut sources = Vec::new();
        // Look up only config keys. Other HELIUM_* variables control tracing.
        for (section, keys) in &Config::every_key() {
            let values = settings[section].as_table_mut().unwrap();
            for key in keys.as_table().unwrap().keys() {
                let name = format!("HELIUM_{section}_{key}").to_ascii_uppercase();
                if let Some(raw) = std::env::var_os(&name) {
                    let raw = raw.to_str().ok_or_else(|| format!("{name} is not UTF-8"))?;
                    let value = raw.parse().map_err(|e| format!("{name}: {e}"))?;
                    values.insert(key.clone(), value);
                    sources.push(format!("{name}={raw}"));
                }
            }
        }
        // Check each layer before the next one can mask a bad value.
        let mut config = checked(settings, "environment")?;
        for arg in &self.overrides {
            let mut settings = toml::Table::try_from(config).expect("Config serializes to TOML");
            let assignment = arg
                .parse::<toml::Table>()
                .map_err(|e| format!("-H{arg}: {e}"))?;
            let mut assignment = assignment.into_iter();
            let (Some((section, toml::Value::Table(fields))), None) =
                (assignment.next(), assignment.next())
            else {
                return Err(format!("expected -Hsection.key=value, got -H{arg}"));
            };
            if fields.len() != 1 {
                return Err(format!("expected one assignment in -H{arg}"));
            }
            settings
                .get_mut(&section)
                .and_then(toml::Value::as_table_mut)
                .ok_or_else(|| format!("unknown section in -H{arg}"))?
                .extend(fields);
            config = checked(settings, arg)?;
            sources.push(format!("-H{arg}"));
        }
        Ok((config, path, sources))
    }
}

fn checked(settings: toml::Table, source: &str) -> Result<Config, String> {
    settings
        .try_into::<Config>()
        .map_err(|e| format!("{source}: {e}"))?
        .validate(Path::new(source))
        .map_err(|e| e.to_string())
}
