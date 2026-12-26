# Umeyama 1988, in Lean

A Lean 4 formalization, in progress, of Umeyama (1988), "An eigendecomposition approach to weighted graph matching problems", <https://doi.org/10.1109/34.6778>.

This paper belongs to the hub [lean4-netsci-alignment](https://github.com/formal-network-science/lean4-netsci-alignment) (Network alignment and comparison), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
