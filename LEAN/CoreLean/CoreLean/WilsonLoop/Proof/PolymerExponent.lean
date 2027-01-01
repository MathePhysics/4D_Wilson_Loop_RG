module

public import CoreLean.WilsonLoop.Proof.PolymerVertexSum
public import CoreLean.WilsonLoop.Proof.StepGroupSize

/-!
# The exponent of a polymer vertex — [WL] `prop:rooted-sums`(iv),(v)

The proof of [WL] `prop:rooted-sums`(iv),(v) bounds the exponent `4 ν s(v) + 2 b(v) + g(v)`
of a polymer vertex by `198 ν`, a share `1 / 800` per cube of the polymer and its clusters,
and a share `1/60 + ν/64 + 3 ν σ(W)/64` per touched member. It then distributes the
exponential over the cubes, the clusters and the members of the vertex, which turns the
weight `w(v) e^{2 b(v) + g(v)}` into the majorant of the display after `eq:root-reduction`.

## Main statements

* `MarkedConstituent.card_vertexCubes_le_polymerCubeSize`: `|K(v)| ≤ s(v)`.
* `StepGroup.four_mul_polymerCubeSize_add_le`: the bound of `4 ν s(v) + 2 b(v)` in the
  proof of `prop:rooted-sums`(iv),(v), from `eq:polymer-cube-set` and `eq:count-conditions`.
* `StepGroup.four_mul_polymerCubeSize_add_rootCharge_le`: the same bound after adding the
  charge `g(v)` of `eq:root-reduction`.
* `Cubes.exp_mul_le_polymerMajorant`: distributing the exponential over the polymer, its
  clusters and the members, for any activity.
* `DressedLoopForm.IsDressed.polymerWeight_mul_exp_le`: the display after
  `eq:root-reduction` for every occurring polymer vertex, with the member product kept.

## Implementation notes

The member product is kept as it is, also when it is empty, so the same bound serves the
vertices of `prop:rooted-sums`(iv) (no members) and (v) (some members). The clusters of the
vertex enter through `Cubes.linkArgument`, and the collar clusters of `prop:collar-count`
are absent here (`T' = ∅`).

## References

[WL] `lem:cube-set-sizes`(ii), `eq:polymer-cube-set`, `eq:polymer-activity`,
`eq:vertex-weights`, `eq:count-conditions`, `eq:root-reduction`, `prop:rooted-sums`(iv),(v).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace MarkedConstituent

variable [Finite κ] (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- The cube set is counted in the number `s(v)` of [WL] `eq:polymer-cube-set`. -/
theorem card_vertexCubes_le_polymerCubeSize (Λ : ℝ) :
    (#(M.vertexCubes Λ) : ℝ) ≤ M.polymerCubeSize Λ :=
  le_add_of_nonneg_right (by positivity)

omit [DecidableEq κ] [Finite κ] in
/-- The number `#(M) + ∑ N(𝒞)` of [WL] `eq:polymer-reach` as a real number. -/
theorem cast_cubeCount :
    (M.cubeCount : ℝ) = #M.polymer + ∑ Γ ∈ M.clusters, Cubes.clusterVolume Γ := by
  simp [cubeCount, Cubes.clusterVolume]

end MarkedConstituent

namespace Cubes

open _root_.CoreLean.PolymerGrid

variable {m : ℕ} {ι β : Type*}

/-- Distribute the exponential of a polymer vertex over its polymer, its clusters and its
members, as in the display after [WL] `eq:root-reduction`. The exponent is at most `198 ν`,
`1 / 800` per cube of the polymer and of the clusters in `T`, and `e W` per member `W ∈ S`.
The activity `a e^{-(r - c) #M} e^{-κ' #Y} ∏ f(W) ∏ ξ(𝒞)` is any of [WL] `eq:polymer-activity`. -/
theorem exp_mul_le_polymerMajorant (B B₀ : Multiset (Finset (Cube m)) → ℝ) {ν a r c κ' E : ℝ}
    (M : Finset (Cube m)) (Y : Finset ι) (T : Finset (Multiset (Finset (Cube m))))
    (S : Finset β) (f e : β → ℝ) (ha : 0 ≤ a) (hB : ∀ Γ, 0 ≤ B Γ) (hf : ∀ W ∈ S, 0 ≤ f W)
    (hE : E ≤ 198 * ν + (#M + ∑ Γ ∈ T, clusterVolume Γ) / 800 + ∑ W ∈ S, e W) :
    Real.exp E * (a * Real.exp (-(r - c) * #M) * Real.exp (-κ' * #Y) * (∏ W ∈ S, f W) *
        ∏ Γ ∈ T, linkArgument B Γ * Real.exp (linkArgument B Γ)) ≤
      polymerMajorant B B₀ ν a r c κ' M Y T ∅ * ∏ W ∈ S, f W * Real.exp (e W) := by
  have hX : 0 ≤ a * Real.exp (-(r - c) * #M) * Real.exp (-κ' * #Y) * (∏ W ∈ S, f W) *
      ∏ Γ ∈ T, linkArgument B Γ * Real.exp (linkArgument B Γ) :=
    mul_nonneg (mul_nonneg (by positivity) (prod_nonneg hf))
      (prod_nonneg fun Γ _ ↦ mul_nonneg (linkArgument_nonneg (hB Γ)) (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hE) hX).trans_eq ?_
  have hM : Real.exp (-(r - c - 1 / 800) * #M) =
      Real.exp (-(r - c) * #M) * Real.exp (#M / 800) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [polymerMajorant, weightedCharge, prod_empty, mul_one, prod_mul_distrib,
    ← Real.exp_sum, ← sum_div, add_div, Real.exp_add, hM]
  ring

end Cubes

namespace StepGroup

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  (A : StepGroup hk' F P)
  {M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le)}
  [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
  (hΛ : 2 ≤ Λ) (hM : .inr M ∈ A.constituents) {ν : ℝ} (hν₀ : 0 ≤ ν)
  (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)

include hF hP hγ hΛ hM hν₀ hν hL

/-- The bound of `4 ν s(v) + 2 b(v)` in the proof of [WL] `prop:rooted-sums`(iv),(v),
from `eq:polymer-cube-set` and the first two conditions of `eq:count-conditions`. -/
theorem four_mul_polymerCubeSize_add_le :
    4 * ν * M.polymerCubeSize Λ + 2 * (ν * #(M.vertexCubes Λ)) ≤
      198 * ν + M.cubeCount / 1600 + ∑ W ∈ M.touched, (1 / 60 + ν / 32 * W.2.size) := by
  have hΛ₀ : (0 : ℝ) < Λ := by linarith
  have hu := one_le_unitConstant (by linarith : 1 ≤ Λ)
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hνΛ : ν * Λ ≤ 1 / (1.2 * 10 ^ 6) := by
    rwa [le_div_iff₀ (by positivity), mul_comm (1.2 * 10 ^ 6 : ℝ), ← mul_assoc,
      ← le_div_iff₀ (by norm_num)] at hν
  have hΛL : Λ * unitConstant Λ / C.L ≤ 1 / (6 * 10 ^ 6) := by
    rw [div_le_div_iff₀ hL₀ (by norm_num)]
    linarith
  have hs := A.polymerCubeSize_le hF hP hγ hΛ (by nlinarith) hM
  have hK := M.card_vertexCubes_le_polymerCubeSize Λ
  have hN : 0 ≤ (M.cubeCount : ℝ) := Nat.cast_nonneg _
  -- each member's share of `6 ν s(v)`
  have hW : ∀ W ∈ M.touched, 6 * ν * (3001 * Λ + 30100 * Λ * (unitConstant Λ * W.2.size) / C.L)
      ≤ 1 / 60 + ν / 32 * W.2.size := by
    intro W _
    have hνσ : 0 ≤ ν * W.2.size := mul_nonneg hν₀ W.2.size_pos.le
    have h := mul_le_mul_of_nonneg_left hΛL hνσ
    have he : 6 * ν * (3001 * Λ + 30100 * Λ * (unitConstant Λ * W.2.size) / C.L) =
        18006 * (ν * Λ) + 180600 * (ν * W.2.size * (Λ * unitConstant Λ / C.L)) := by ring
    rw [he]
    linarith
  calc 4 * ν * M.polymerCubeSize Λ + 2 * (ν * #(M.vertexCubes Λ))
      ≤ 6 * ν * M.polymerCubeSize Λ := by nlinarith
    _ ≤ 6 * ν * (33 + 121 * Λ * M.cubeCount +
          ∑ W ∈ M.touched, (3001 * Λ + 30100 * Λ * (unitConstant Λ * W.2.size) / C.L)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 198 * ν + 726 * (ν * Λ) * M.cubeCount + ∑ W ∈ M.touched,
          6 * ν * (3001 * Λ + 30100 * Λ * (unitConstant Λ * W.2.size) / C.L) := by
        rw [mul_add, mul_sum]
        ring
    _ ≤ _ := by
        gcongr ?_ + ?_
        · nlinarith
        · exact sum_le_sum hW

/-- The exponent of the weight on the right of [WL] `eq:root-reduction`: with the charge
`g(v)`, each cube of the polymer and its clusters costs `1 / 800`, and each member `W`
costs `1/60 + ν/64 + 3 ν σ(W)/64` (the exponent of `ω(W)` in `prop:rooted-sums`(iv),(v)). -/
theorem four_mul_polymerCubeSize_add_rootCharge_le :
    4 * ν * M.polymerCubeSize Λ + 2 * (ν * #(M.vertexCubes Λ)) + M.rootCharge ν ≤
      198 * ν + M.cubeCount / 800 +
        ∑ W ∈ M.touched, (1 / 60 + ν / 64 + 3 / 64 * ν * W.2.size) := by
  have h := A.four_mul_polymerCubeSize_add_le hF hP hγ hΛ hM hν₀ hν hL
  have he : 198 * ν + M.cubeCount / 1600 + ∑ W ∈ M.touched, (1 / 60 + ν / 32 * W.2.size) +
      M.rootCharge ν = 198 * ν + M.cubeCount / 800 +
        ∑ W ∈ M.touched, (1 / 60 + ν / 64 + 3 / 64 * ν * W.2.size) := by
    rw [MarkedConstituent.rootCharge, mul_sum, add_add_add_comm, ← sum_add_distrib]
    ring_nf
  exact (add_le_add h le_rfl).trans_eq he

end StepGroup

namespace DressedLoopForm.IsDressed

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  [Fintype κ] {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}

/-- **The display after [WL] `eq:root-reduction`** for an occurring polymer vertex `v`: the
weight `w(v) e^{2 b(v) + g(v)}` of `eq:vertex-weights` is at most the majorant
`e^{198 ν} 𝔞_v e^{-(r_κ - c - 1/800) #(M)} e^{-κ' #(𝔜_v)} ∏_𝒞 ξ(𝒞) e^{N(𝒞)/800} ∏_W ω(W)`.
The activity is that of `eq:polymer-activity` with any amplitude `α`, rates `r`, `u`, `κ'`,
cluster bounds `B` and member norms `f`; the member product is kept, also when it is empty. -/
theorem polymerWeight_mul_exp_le (hF : F.IsDressed π c b a hG)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    {v : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
      (TermGroup C γ t.label.ord_le)}
    (hv : .inr v ∈ StepGroup.occurringVertices hk' F P)
    (B : Multiset (Finset (C.pi (k + 1) hk').Idx) → ℝ) (f : TermGroup C γ t.label.ord_le → ℝ)
    {α : ℝ} (r u κ' : ℝ) (hα : 0 ≤ α) (hB : ∀ Γ, 0 ≤ B Γ) (hf : ∀ W ∈ v.touched, 0 ≤ f W) :
    Real.exp (4 * c.ν * v.polymerCubeSize Λ + 2 * (c.ν * #(v.vertexCubes Λ)) +
      v.rootCharge c.ν) *
      (α * Real.exp (-(r - u) * #v.polymer) * Real.exp (-κ' * #(v.components.sup id)) *
        (∏ W ∈ v.touched, f W) *
        ∏ Γ ∈ v.clusters, Cubes.linkArgument B Γ * Real.exp (Cubes.linkArgument B Γ)) ≤
    Cubes.polymerMajorant B 0 c.ν α r u κ' v.polymer (v.components.sup id) v.clusters ∅ *
      ∏ W ∈ v.touched, f W * Real.exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size) := by
  obtain ⟨A, hA⟩ := StepGroup.mem_occurringVertices.1 hv
  obtain ⟨M, hM, rfl⟩ := A.exists_forgetLinks_eq_of_mem_vertexSet hA
  refine Cubes.exp_mul_le_polymerMajorant B 0 _ _ _ _ f _ hα hB hf ?_
  have hE := A.four_mul_polymerCubeSize_add_rootCharge_le hF hP hγ hΛ hM c.ν_pos.le hν hL
  simpa only [MarkedConstituent.polymerCubeSize_forgetLinks,
    MarkedConstituent.vertexCubes_forgetLinks, MarkedConstituent.rootCharge_forgetLinks,
    MarkedConstituent.polymer_forgetLinks, MarkedConstituent.clusters_forgetLinks,
    MarkedConstituent.touched_forgetLinks, M.cast_cubeCount] using hE

end DressedLoopForm.IsDressed

end CoreLean.WilsonLoop
