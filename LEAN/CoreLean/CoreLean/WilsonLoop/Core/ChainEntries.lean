module

public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.InteriorReading

/-!
# The second entries of the chain, and frames

A term of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is a function of a pair, so that each
configuration of the chain needs a second entry.  By `def:chain-entries` it is the current of the
configuration.  The terms are read at the pair of a *frame*: a configuration `W = e^{ia₀𝔜}W₀` which
is a move of a base `W₀`, and a complex gauge transformation `k` with `c = W^k`.

## Main definitions

* `CoreLean.WilsonLoop.IsFrame`: `(W, k)` is a frame of `c` over `W₀` on the bonds of `Y`
  (`def:chain-entries`(i)).
* `CoreLean.WilsonLoop.Label.AreSmallOld.firstPair`, `.secondPair`, `.thirdPair`: the pairs
  `(c_i, 𝕁_i)` of the chain with `𝕁_i = J(c_i)` (`def:chain-entries`(iii)).

## Main statements

* `CoreLean.WilsonLoop.IsFrame.eqOnInterior_gauge`: the pair of `c` is the transform by `k` of the
  pair of `W`, and `CoreLean.WilsonLoop.IsFrame.current_eq`: `J(W) = Ad_k⁻¹ J(c)`
  (`eq:first-entry`).
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsChainOf.eqOnInterior`: **`prop:chain-entries`**.

## Implementation notes

* **The interior bonds.**  The current at a bond reads the plaquettes which contain it, so that the
  second entries are asked at the interior bonds of the domain only (`innerBondsIn`), and two pairs
  are compared by `PairOn.EqOnInterior`.
* **The base.**  A frame is defined over any configuration `W₀`.  That `W₀` is a base over a
  reference field (`IsBase`) is a condition of the results which bound `𝔜`.
* **What is not here.**  That the three configurations of the chain have frames is `lem:chain-link`.
  The minimiser of the argument (`def:chain-entries`(ii)) is defined with `lem:collar-flow`.  The
  configuration `R` of `prop:third-pair`, for a domain with a treated component, is not defined.

## References

* Core, `def:chain-entries`, `eq:first-entry`, `prop:chain-entries`, `eq:entries-real`,
  `prop:chain-real`, `def:current`, `eq:current-covariance`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Frames -/

section Frame

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

/-- **The pair of a configuration reads it on the bonds of `X`** (Core, `def:current`), but for the
second entry at the bonds which are not interior. -/
theorem EqOnBondsIn.eqOnInterior_ofCurrent {X : Finset (Site n)} {U U' : Config N n}
    (h : EqOnBondsIn X U U') (a : ℂ) (hG : G.LieInput) :
    (PairOn.ofCurrent a hG X U).EqOnInterior (PairOn.ofCurrent a hG X U') :=
  ⟨funext fun b ↦ h b.1 b.2, fun _ hb ↦ current_congr_of_eqOnBondsIn a hG h hb⟩

variable (G) in
/-- **A frame of a configuration `c` on the bonds of a domain `Y`** (Core, `def:chain-entries`(i)):
a pair `(W, k)` of a configuration `W = e^{ia𝔜}W₀` on these bonds, with a `1`-form `𝔜` with values
in `𝔤^c`, and of a complex gauge transformation `k` of the sites of `Y`, such that `c = W^k`.  The
spacing `a` is `a₀` in the Core.  The configurations are configurations of the torus which are read
on the bonds of `Y`, and `k` is read at the sites of `Y`. -/
structure IsFrame (a : ℂ) (Y : Finset (Site n)) (W₀ c W : Config N n)
    (k : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  /-- `W = e^{ia𝔜}W₀` with `𝔜` in `𝔤^c`. -/
  exists_form : ∃ A : Form1 N n, (∀ b ∈ bondsIn Y, A b.1 b.2 ∈ G.lieC) ∧
    EqOnBondsIn Y W (expMul a A W₀)
  /-- `k` has its values in `G^c`. -/
  mem_complexified : ∀ x ∈ Y, k x ∈ G.complexified
  /-- `c = W^k`. -/
  eq_gauge : EqOnBondsIn Y c (W.gauge k)

namespace IsFrame

variable {a : ℂ} {Y : Finset (Site n)} {W₀ c W : Config N n}
  {k : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The pair of `c` is the transform by `k` of the pair of the frame** (Core, `eq:first-entry`
with `def:current`(ii)): `(c, J(c)) = (W, J(W))^k` at the interior bonds of `Y`. -/
theorem eqOnInterior_gauge (h : IsFrame G a Y W₀ c W k) (hG : G.LieInput) :
    (PairOn.ofCurrent a hG Y c).EqOnInterior ((PairOn.ofCurrent a hG Y W).gauge k) := by
  classical
  -- off `Y` the transformation is not read, and may be `1`
  set k' : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ := fun x ↦ if x ∈ Y then k x else 1
  have hk {x : Site n} (hx : x ∈ Y) : k' x = k x := ite_eq_left hx
  have hk' (x : Site n) : k' x ∈ G.complexified := by
    by_cases hx : x ∈ Y
    · exact hk hx ▸ h.mem_complexified x hx
    · simp [k', hx, G.complexified.one_mem]
  have hc : EqOnBondsIn Y c (W.gauge k') := fun b hb ↦ by
    obtain ⟨hx, hxμ⟩ := mem_bondsIn.1 hb
    rw [h.eq_gauge b hb, Config.gauge, Config.gauge, hk hx, hk hxμ]
  refine (hc.eqOnInterior_ofCurrent a hG).trans ?_
  rw [PairOn.ofCurrent_gauge a hG W hk']
  refine ⟨funext fun b ↦ ?_, fun b _ ↦ ?_⟩ <;> obtain ⟨hx, hxμ⟩ := mem_bondsIn.1 b.2
  · rw [PairOn.gauge_U, PairOn.gauge_U, hk hx, hk hxμ]
  · rw [PairOn.gauge_J, PairOn.gauge_J, hk hx]

/-- **The second entry in a frame** (Core, `eq:first-entry`): `J(W) = Ad_k⁻¹ J(c)` at the interior
bonds of `Y`, with the adjoint action of `k(b₋)` at a bond `b`, by the covariance of the current
(`eq:current-covariance`). -/
theorem current_eq (h : IsFrame G a Y W₀ c W k) (hG : G.LieInput) {b : Fin 4 × Site n}
    (hb : b ∈ innerBondsIn Y) :
    current a hG W b.1 b.2 = Ad (k b.2)⁻¹ (current a hG c b.1 b.2) := by
  have hJ : current a hG c b.1 b.2 = Ad (k b.2) (current a hG W b.1 b.2) :=
    (h.eqOnInterior_gauge hG).2 ⟨b, innerBondsIn_subset_bondsIn Y hb⟩ hb
  rw [hJ, ← Ad_mul]
  simp

end IsFrame

end Frame

/-! ### The second entries of the chain -/

namespace Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace AreSmallOld

section Pairs

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
  (Wp Y₁ Y₂ Y₃ : Finset (Site C.size)) (Z : ℓ.ChainCentre G) (A : ℓ.ChainArguments N)

/-- **The pair `(c₃, 𝕁₃)` of the first configuration** of the chain (Core,
`def:chain-entries`(iii)), on the domain of `c₃`: its second entry is the current `𝕁₃ = J(c₃)`, at
the interior bonds. -/
def firstPair : PairOn N (Y₃ ∩ (Wp ∪ ℓ.treatedRegion 𝒳)) :=
  .ofCurrent (C.spacing 0 : ℂ) 𝔟.hG _ (h𝒳.firstConfig 𝔟 hL Wp Y₃ Z A)

/-- **The pair `(c₂, 𝕁₂)` of the second configuration** of the chain (Core,
`def:chain-entries`(iii)), with `𝕁₂ = J(c₂)` at the interior bonds of the domain of `c₂`. -/
def secondPair : PairOn N (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ Wp)) :=
  .ofCurrent (C.spacing 0 : ℂ) 𝔟.hG _ (h𝒳.secondConfig 𝔟 hL Wp Y₂ Y₃ Z A)

/-- **The pair `(c₁, 𝕁₁)` of the third configuration** of the chain (Core,
`def:chain-entries`(iii)), with `𝕁₁ = J(c₁)` at the interior bonds of the domain of `c₁`. -/
def thirdPair : PairOn N (Y₁ ∩ (Wp ∪ ℓ.treatedRegion 𝒳)) :=
  .ofCurrent (C.spacing 0 : ℂ) 𝔟.hG _ (h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ Z A)

end Pairs

namespace IsChainOf

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {Wp Y₁ Y₂ Y₃ : Finset (Site C.size)} {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N}
  {U₃ U₂ U₁ : GField G C.size}

/-- **The pairs of the chain at the new background** (Core, `prop:chain-entries`, `eq:entries-real`)
are those of the members: where the configurations of the chain are the restrictions of `U₃`, `U₂`,
`U₁` (`U_{n,Λ}`, `U_{1,2}`, `U^{(0)}_n` by `prop:chain-real`), their pairs are the pairs of these
fields with their currents, at the interior bonds of the three domains.  In the Core the
configurations are supposed to have frames, which this does not use. -/
theorem eqOnInterior (h : h𝒳.IsChainOf 𝔟 hL Wp Y₁ Y₂ Y₃ Z A U₃ U₂ U₁) :
    (h𝒳.firstPair 𝔟 hL Wp Y₃ Z A).EqOnInterior (.ofCurrent (C.spacing 0 : ℂ) 𝔟.hG _ U₃.toConfig) ∧
      (h𝒳.secondPair 𝔟 hL Wp Y₂ Y₃ Z A).EqOnInterior
        (.ofCurrent (C.spacing 0 : ℂ) 𝔟.hG _ U₂.toConfig) ∧
      (h𝒳.thirdPair 𝔟 hL Wp Y₁ Y₂ Y₃ Z A).EqOnInterior
        (.ofCurrent (C.spacing 0 : ℂ) 𝔟.hG _ U₁.toConfig) :=
  ⟨h.firstConfig_eq.eqOnInterior_ofCurrent _ _, h.secondConfig_eq.eqOnInterior_ofCurrent _ _,
    EqOnBondsIn.eqOnInterior_ofCurrent
      (fun b hb ↦ h.thirdConfig_eq b (bondsIn_mono Finset.inter_subset_left hb)) _ _⟩

end IsChainOf

end AreSmallOld

end Label

end CoreLean.WilsonLoop
