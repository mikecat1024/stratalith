mod document;
mod exchange;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let address = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "127.0.0.1:9001".into());
    let result = exchange::edit_concurrently(&address)?;
    println!("Alice: {}\nBob: {}", result.alice, result.bob);
    Ok(())
}
