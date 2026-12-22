pub type HashMap<K, V> = indexmap::IndexMap<K, V>;

pub fn log_dir() -> Option<String> {
    std::env::var("HELIUM_VIZ").ok().filter(|s| !s.is_empty())
}
