module

public import CoreLean.RemSumLocal
public import CoreLean.RemRegroup

@[expose] public section

/-! # The potentials of the constituents: the regrouping

BALABAN_CORE.tex, proof of `prop:localised-action`, "The expansions and the potentials": `eq:potential-background`,
`𝐕(Y; A) ≔ 𝐕_g(Y; A) + 𝐕_J(Y; A) + Σ'_𝔠 f_{𝔠,Y}(A) + Σ_□Σ_{Y₀ : Y₀^{∼2} = Y} f_{□,Y₀}(A)`, "the third term being the sum
over the constituents of the first two kinds with `Y_𝔠 ⊂ Y` and the fourth over those of the third kind and the connected
unions `Y₀ ⊃ □̂₀` with `Y₀^{∼2} = Y`"; and in (i), "exchanging the finite sums".

The combinatorial part, for terms `t(𝔠, σ)` (the terms of `eq:constituent-expansion`, `σ` the cells of `Y₀` outside the
centre `C(𝔠)`) and a map `e` of the unions (`Y₀ ↦ Y₀^{∼2}`): `Vcons` is the sum of the last two terms of
`eq:potential-background` at `Y`, and `sum_Vcons` shows that its sum over the unions `Y` of a finite universe `𝒰` of
cells is the sum over all constituents and all `σ` disjoint from their centres (`regroupU`, and the fibres of `e`).
* `Vcons`, `sum_Vcons`. -/

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {α κ M : Type*} [DecidableEq α] [AddCommMonoid M]

open Classical in
/-- **The last two terms of `eq:potential-background`**: the constituents `k ∈ K₁₂` of the first two kinds with
`C(k) ⊆ Y` and the term `t(k, Y∖C(k))`, and the constituents `k ∈ K₃` of the third kind with the unions `Y₀ ⊇ C(k)`,
`e(Y₀) = Y`, and the terms `t(k, Y₀∖C(k))`. -/
def Vcons (𝒰 : Finset α) (K₁₂ K₃ : Finset κ) (C : κ → Finset α) (e : Finset α → Finset α)
    (t : κ → Finset α → M) (Y : Finset α) : M :=
  (∑ k ∈ K₁₂.filter (fun k => C k ⊆ Y), t k (Y \ C k)) +
    ∑ Y₀ ∈ 𝒰.powerset.filter (fun Y₀ => e Y₀ = Y), ∑ k ∈ K₃.filter (fun k => C k ⊆ Y₀), t k (Y₀ \ C k)

open Classical in
/-- **The regrouping of the constituents** (see the module documentation). -/
theorem sum_Vcons (𝒰 : Finset α) (K₁₂ K₃ : Finset κ) (C : κ → Finset α) (hC₁₂ : ∀ k ∈ K₁₂, C k ⊆ 𝒰)
    (hC₃ : ∀ k ∈ K₃, C k ⊆ 𝒰) (e : Finset α → Finset α) (he : ∀ Y₀ ⊆ 𝒰, e Y₀ ⊆ 𝒰) (t : κ → Finset α → M) :
    ∑ Y ∈ 𝒰.powerset, Vcons 𝒰 K₁₂ K₃ C e t Y =
      (∑ k ∈ K₁₂, ∑ σ ∈ 𝒰.powerset.filter (fun σ => Disjoint σ (C k)), t k σ) +
        ∑ k ∈ K₃, ∑ σ ∈ 𝒰.powerset.filter (fun σ => Disjoint σ (C k)), t k σ := by
  unfold Vcons
  rw [Finset.sum_add_distrib, regroupU 𝒰 K₁₂ C hC₁₂ t, regroupU 𝒰 K₃ C hC₃ t]
  congr 1
  exact Finset.sum_fiberwise_of_maps_to (g := e) (fun Y₀ hY₀ => Finset.mem_powerset.2 (he Y₀ (Finset.mem_powerset.1 hY₀)))
    (fun Y₀ => ∑ k ∈ K₃.filter (fun k => C k ⊆ Y₀), t k (Y₀ \ C k))

end RemainderLocal
end CoreLean
