module

public import CoreLean.SBW53

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the family of `R_C`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the family of `R_C`" (l. 9944):
`R_C = -Σ_□((1 - χ_□)Q'G'G'𝒬_□ - χ_□Q'G'G'𝒵_□ - χ_□Q'G'𝒵'_□ + ℰ_□)`. "The first sum is expanded by Lemma
`walk-calculus`(ii) with `n = 3`, … `S = 4`, the restrictions `1_{Y_0} = 1 - χ_□` and `1_{Y_3}` to the points of `𝐁` in
`□`, … and `D = M_w/L³` …. The second and the third are expanded in the same way with `n = 3` and `n = 2` and without a
distance …. With the family `ℰ_□`, … the union of the four families is a family with the constants `(θ_C, 0, ¼δ_b)`,
which is an expansion of `R_C`."

`rc_family`: given, at a common rate `δ`, the families of `𝒜 = Q'G'` and `𝒢 = G'` (exponents `2`) and of the terms
`𝒬_□`, `𝒵_□`, `𝒵'_□`, `ℰ_□` of one cube (exponents `-4`, `-4`, `-2`, `0`), all as families of sources: the products
`-(1_{Y₀(□)}𝒜𝒢𝒬_□1_{Y₃(□)})`, `1_{χ_□}𝒜𝒢𝒵_□`, `1_{χ_□}𝒜𝒵'_□` and `-ℰ_□`, with `Y₀(□)` the points of `𝐁` outside `χ_□`,
`Y₃(□)` those with `h_□ ≠ 0` and `1_{χ_□}` the restriction to the points of `𝐁` in `χ_□`, form a family with the constants
`(θ, 0, δ/4)`,
`θ = e^{-δM_w/4L³}(cN'')²B_𝒜B_𝒢B_𝒬 + (cN'')²B_𝒜B_𝒢B_𝒵 + cN''B_𝒜B_{𝒵'} + B_ℰ`, `c = c₁(¼, δ)L⁴`, which is an expansion of
the sum over the cubes of these four operators wherever the families of `𝒜` and `𝒢` are expansions. The first part has
the factor `e^{-δM_w/4L³}` by the separation clause of `walk_calculus_T`(ii) and `far_chi`; the exponents `2, 2, -4` and
`2, -2` give `S = 4`.
* `Yout`, `Yin`, `Yh`, `rcTerm`, `RcIdx`, `rcWalk`, `rcOp`, `rc_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
  (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)

/-- The points of `𝐁` outside the support of `χ_□`. -/
abbrev Yout (q : Cube S hM hR) : Option (Set (Bp S)) := some {y : Bp S | WalkLocal.chiC hM hR (q := q) y.1 = 0}

/-- The points of `𝐁` in the support of `χ_□`. -/
abbrev Yin (q : Cube S hM hR) : Option (Set (Bp S)) := some {y : Bp S | WalkLocal.chiC hM hR (q := q) y.1 ≠ 0}

/-- The points of `𝐁` where `h_□ ≠ 0`. -/
abbrev Yh {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) :
    Option (Set (Bp S)) :=
  some {y : Bp S | hWDir S hM hR hD q y.1 ≠ 0}

/-- **The term of `R_C` of one cube**, with the maps `𝒜`, `𝒢` and the terms `𝒬_□`, `𝒵_□`, `𝒵'_□`, `ℰ_□`. -/
def rcTerm {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) (A Gm Q Z1 Z2 E : Op) :
    Op :=
  -prod3op (Yout q) (Yh hD q) A Gm Q + prod3op (Yin q) none A Gm Z1 + prod2op (Yin q) none A Z2 - E

/-- The indices of the family of `R_C`: the linked triples and pairs of the three products, and the cubes. -/
abbrev RcIdx {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {IA IG : Type}
    (ωA : IA → RWalk hD RW) (ωG : IG → RWalk hD RW)
    (ωQ ωZ1 ωZ2 : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW) : Type :=
  ((Lk3 ωA ωG ωQ ⊕ Lk3 ωA ωG ωZ1) ⊕ Lk2 ωA ωZ2) ⊕ {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}

/-- **The walks of the family of `R_C`**: the concatenations of the linked triples and pairs, and the walks of `ℰ_□`. -/
def rcWalk {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {IA IG : Type}
    {ωA : IA → RWalk hD RW} {ωG : IG → RWalk hD RW}
    {ωQ ωZ1 ωZ2 : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW}
    (ωE : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW) :
    RcIdx ωA ωG ωQ ωZ1 ωZ2 → RWalk hD RW :=
  Sum.elim (Sum.elim (Sum.elim cat3 cat3) cat2) ωE

/-- **The terms of the family of `R_C`**: `-(1_{Y₀(□)}𝒜𝒢𝒬_□1_{Y₃(□)})`, `1_{χ_□}𝒜𝒢𝒵_□`, `1_{χ_□}𝒜𝒵'_□` and `-ℰ_□`. -/
def rcOp {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {RW : ℕ} {IA IG : Type}
    {ωA : IA → RWalk hD RW} {ωG : IG → RWalk hD RW}
    {ωQ ωZ1 ωZ2 : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW}
    (KA : IA → Quad S N → Op) (KG : IG → Quad S N → Op)
    (KQ KZ1 KZ2 KE : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → Quad S N → Op) :
    RcIdx ωA ωG ωQ ωZ1 ωZ2 → Quad S N → Op :=
  Sum.elim (Sum.elim (Sum.elim
    (fun j Φ => -prod3op (Yout (Subtype.val (j.1 2))) (Yh hD (Subtype.val (j.1 2))) (KA (j.1 0) Φ) (KG (j.1 1) Φ)
      (KQ (j.1 2) Φ))
    (fun j Φ => prod3op (Yin (Subtype.val (j.1 2))) none (KA (j.1 0) Φ) (KG (j.1 1) Φ) (KZ1 (j.1 2) Φ)))
    (fun j Φ => prod2op (Yin (Subtype.val (j.1 1))) none (KA (j.1 0) Φ) (KZ2 (j.1 1) Φ)))
    (fun q Φ => -KE q Φ)

/-- **The family of `R_C`.** -/
theorem rc_family (G : GaugeGroup N) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (RW : ℕ)
    (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 4 * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {IA IG : Type} {ωA : IA → RWalk hD RW} {bA : IA → ℝ} {KA : IA → Quad S N → Op} {BA : ℝ}
    {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → Op} {BG : ℝ}
    {ωQ ωZ1 ωZ2 ωE : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW}
    {KQ KZ1 KZ2 KE : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → Quad S N → Op}
    {BQ BZ1 BZ2 BE : ℝ}
    (hA : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 BA 2 δ ωA bA KA)
    (hG : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 BG 2 δ ωG bG KG)
    (hQ : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 BQ (-4) δ ωQ (fun _ => BQ) KQ)
    (hZ1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 BZ1 (-4) δ ωZ1 (fun _ => BZ1) KZ1)
    (hZ2 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 BZ2 (-2) δ ωZ2 (fun _ => BZ2) KZ2)
    (hE : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 BE 0 δ ωE (fun _ => BE) KE) :
    let c := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ)
    let D := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3
    let θ := Real.exp (-(δ * D / 4)) * ((c * countN2 S.L RW) ^ 2 * (BA * BG * BQ)) +
      (c * countN2 S.L RW) ^ 2 * (BA * BG * BZ1) + c * countN2 S.L RW * (BA * BZ2) + BE
    ∃ b : RcIdx ωA ωG ωQ ωZ1 ωZ2 → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 θ 0 (δ / 4) (rcWalk ωE) b
        (rcOp hD KA KG KQ KZ1 KZ2 KE) ∧
      ∀ (Φ : Quad S N) (OpA OpG : Op), Admissible hD RW 𝔔 Set.univ Φ → IsWalkExpansion KA Φ OpA →
        IsWalkExpansion KG Φ OpG →
        IsWalkExpansion (rcOp hD (ωA := ωA) (ωG := ωG) (ωQ := ωQ) (ωZ1 := ωZ1) (ωZ2 := ωZ2) KA KG KQ KZ1 KZ2 KE) Φ (∑ q, rcTerm hD q.1 OpA OpG (KQ q Φ) (KZ1 q Φ) (KZ2 q Φ) (KE q Φ)) := by
  intro c D θ
  have hSc : (0 : ℝ) ≤ 4 := by norm_num
  have hp1 : |(((2 + -4 : ℤ)) : ℝ)| ≤ 4 := by norm_num
  have hp2 : |((-4 : ℤ) : ℝ)| ≤ 4 := by norm_num
  have hp3 : |((-2 : ℤ) : ℝ)| ≤ 4 := by norm_num
  have hD0 : 0 ≤ D := by positivity
  have hsrc : ∀ U f y, 0 ≤ (sourceKind (N := N) (S := S)).blk U f y := fun _ _ _ => supSet_nonneg' _ _
  -- the first part, with the separation `M_w/L³`
  obtain ⟨-, hF1⟩ := prod3_fam G hD RW h28 hsep hδ hSc hr1 hlog hA hG hQ hp1 hp2
    (fun q => Yout q.1) (fun q => Yh hD q.1)
  have hF1' := hF1 D hD0 fun q y y' hy hy' => by
    have hy0 : WalkLocal.chiC hM hR (q := q.1) y.1 = 0 := hy
    have hfar : ¬ dist (S.ef y.1) (cubeC hM hR (q := q.1)) ≤ 2 * sM S q.1.1 := by
      rcases chiC_cases q.1 y.1 with ⟨-, h⟩ | ⟨h1, -⟩
      · exact h
      · rw [h1] at hy0
        exact absurd hy0 one_ne_zero
    exact far_chi hD q.2 hfar hy'
  -- the second and the third parts
  obtain ⟨hF2, -⟩ := prod3_fam G hD RW h28 hsep hδ hSc hr1 hlog hA hG hZ1 hp1 hp2
    (fun q => Yin q.1) (fun _ => none)
  have hF3 := prod2_fam G hD RW h28 hsep hδ hSc hr1 hlog hA hZ2 hp3 (fun q => Yin q.1) (fun _ => none)
  -- the rates `δ/4`, the exponents `0` and the signs
  have h1 := (hF1'.recast rfl (by norm_num : (2 + 2 + -4 : ℤ) = 0) (fun _ => rfl) (fun _ _ => rfl)).neg
  have h2 := (hF2.mono_rate hsrc (by linarith : δ / 4 ≤ δ / 2)).recast rfl (by norm_num : (2 + 2 + -4 : ℤ) = 0)
    (fun _ => rfl) (fun _ _ => rfl)
  have h3 := (hF3.mono_rate hsrc (by linarith : δ / 4 ≤ δ / 2)).recast rfl (by norm_num : (2 + -2 : ℤ) = 0)
    (fun _ => rfl) (fun _ _ => rfl)
  have h4 := (hE.mono_rate hsrc (by linarith : δ / 4 ≤ δ)).neg
  refine ⟨_, ((h1.sumElim h2).sumElim h3).sumElim h4, fun Φ OpA OpG hΦ heA heG f => ?_⟩
  have e1 := prod3_exp G hD RW h28 hsep hδ hSc hr1 hlog hA hG hQ hp1 hp2 (fun q => Yout q.1) (fun q => Yh hD q.1)
    Φ OpA OpG hΦ heA heG f
  have e2 := prod3_exp G hD RW h28 hsep hδ hSc hr1 hlog hA hG hZ1 hp1 hp2 (fun q => Yin q.1) (fun _ => none)
    Φ OpA OpG hΦ heA heG f
  have e3 := prod2_exp G hD RW h28 hsep hδ hSc hr1 hlog hA hZ2 hp3 (fun q => Yin q.1) (fun _ => none)
    Φ OpA hΦ heA f
  have e4 : HasSum (fun q => KE q Φ f) (∑ q, KE q Φ f) := hasSum_fintype _
  have hse : ∀ {α β : Type} {u : α → Fine → Mat} {v : β → Fine → Mat} {a b : Fine → Mat}, HasSum u a →
      HasSum v b → HasSum (Sum.elim u v) (a + b) := fun hu hv => HasSum.sum hu hv
  have hs := hse (hse (hse e1.neg e2) e3) e4.neg
  convert hs using 1
  · funext ι
    rcases ι with ((j | j) | j) | j <;> rfl
  · simp only [rcTerm, ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.neg_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    abel

end WalkFamilies
end CoreLean

end
