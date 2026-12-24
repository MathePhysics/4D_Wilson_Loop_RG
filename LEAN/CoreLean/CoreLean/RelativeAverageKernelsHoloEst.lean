/-
`lem:average-kernels` of BALABAN_CORE.tex, continued: `lem:holomorphic-estimates`.

Part 8 of the declarations of `RelativeAverageKernels`, which imports all parts; the parts are a linear chain in the
original order. The estimates themselves (`holomorphic_estimates`, `remainder_lip`) are in
`CoreLean.HolomorphicEstimates`, which depends only on `CoreLean.SchwarzCauchy`; this part re-exports them.
-/
module

public import CoreLean.RelativeAverageKernelsLocality
public import CoreLean.HolomorphicEstimates

@[expose] public section
