module

public import CoreLean.RetainedComplexCurrentProjectionAnalytic
public import CoreLean.RetainedNestedDirichlet

@[expose] public section

/-! The transported test map and the complex current on the inner domain. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  BlockFormDirichlet BlockFormDirichlet.LayerBump PairConcrete WalkLocal SFBounds
  SmallFieldBlocks ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows" => (LBond S → Mat)
local notation "Q[" V "]" => Qseq S (fun _ => True) (fun U : Matˣ => LogM (U : Mat)) V

/-- On a wide domain the positive transported bumps lie inside the
Dirichlet space, and the initial-scale bumps are the input bonds themselves. -/
theorem retained_complex_test_field_supported (hG : G.LieInput) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (U : Cfg) (hU : LatticeKappa.IsGField G U) (ν : Rows)
    (hν : RetainedDirichletLayerSupport ΩD ν) (hLie : ∀ c, ν c ∈ G.lieC) :
    let F := complexCurrentTestField S U ν
    piF1 hG (S.ef ⁻¹' ΩD) F = F := by
  intro F
  have hD : S.Ω 1 ⊆ ΩD := fun y hy => retained_nested_wide_margin ΩD hΩ y hy y
    (by rw [dist_self]; positivity [Lattices.sp_pos (k := S.k) S.Lpos 1])
  funext i x
  change (bondsOf (S.ef ⁻¹' ΩD) i).indicator (fun z => piProj hG (F i z)) x = F i x
  by_cases h : x ∈ bondsOf (S.ef ⁻¹' ΩD) i
  · rw [Set.indicator_of_mem h]
    exact RelativeAverage.piProj_self hG (complexCurrentTestField_mem S hG U hU ν hLie i x)
  · rw [Set.indicator_of_notMem h]
    symm
    change (∑ c, (coefficient S c i x : ℂ) • Ad (U.hol (transportPath S c x)) (ν c)) = 0
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : c ∈ retainedLayerBonds S ΩD
    · rw [coefficient_zero_outside S ΩD hD c hc i x h,Complex.ofReal_zero,zero_smul]
    · rw [hν c hc]
      simp [Ad]

/-- The full average of a supported form is zero on each omitted layer
row. Such rows are at scale zero, where the average reads one bond. -/
theorem retained_complex_average_supported (hG : G.LieInput) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (V : Cfg) (A : Forms)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
    RetainedDirichletLayerSupport ΩD (Q[V] A) := by
  intro c hc
  have hsc : c.scale = 0 := Nat.eq_zero_of_not_pos
    (fun hp => hc (retained_of_scale_pos S ΩD hRM (retained_nested_wide_margin ΩD hΩ) c hp))
  let x := crd S 0 c.val.2.1
  let i := c.val.2.2
  have hx : S.ef x = c.val.2.1 := ef_crd0 S (T_zero_of_mem S c.property.2.1)
  have hout : x ∉ bondsOf (S.ef ⁻¹' ΩD) i := by
    intro h
    have h₀ : S.ef x ∈ ΩD := h.1
    have h₁ : S.ef (x+unit _ i) ∈ ΩD := h.2
    rw [hx] at h₀
    rw [ef_add_unit,hx,← hsc] at h₁
    exact hc ⟨h₀,h₁⟩
  rw [Qseq_scale_zero S _ _ _ _ c hsc]
  have h := congrFun (congrFun hA i) x
  change (bondsOf (S.ef ⁻¹' ΩD) i).indicator (fun z => piProj hG (A i z)) x = A i x at h
  rw [Set.indicator_of_notMem hout] at h
  exact h.symm

/-- The inverse of the averaged test preserves the supported Lie rows.
The restriction is an endomorphism of their finite-dimensional space. -/
theorem retained_complex_test_inverse_supported (hG : G.LieInput) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U V : Cfg) (hU : LatticeKappa.IsGField G U)
    (T : Module.End ℂ Rows)
    (hLeft : ∀ ν, T (Q[V] (complexCurrentTestField S U ν)) = ν)
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lieC) → ∀ c, Q[V] A c ∈ G.lieC)
    (ν : Rows) (hν : RetainedDirichletLayerSupport ΩD ν) (hLie : ∀ c, ν c ∈ G.lieC) :
    RetainedDirichletLayerSupport ΩD (T ν) ∧ (∀ c, T ν c ∈ G.lieC) := by
  classical
  let W : Submodule ℂ Rows := Submodule.pi Set.univ fun c => if c ∈ retainedLayerBonds S ΩD then
    G.lieCSubmodule hG else ⊥
  have hW (v : Rows) :
      v ∈ W ↔ RetainedDirichletLayerSupport ΩD v ∧ (∀ c, v c ∈ G.lieC) := by
    constructor
    · intro hv
      have hz (c : LBond S) :
          v c ∈ (if c ∈ retainedLayerBonds S ΩD then G.lieCSubmodule hG else ⊥ : Submodule ℂ Mat) :=
        hv c (Set.mem_univ c)
      have hOut (c : LBond S) (hc : c ∉ retainedLayerBonds S ΩD) : v c = 0 := by
        have he := hz c
        rw [if_neg hc] at he
        exact (Submodule.mem_bot ℂ).1 he
      refine ⟨fun c hc => ?_,fun c => ?_⟩
      · exact hOut c hc
      · by_cases hc : c ∈ retainedLayerBonds S ΩD
        · have he := hz c
          rw [if_pos hc] at he
          exact he
        · rw [hOut c hc]
          exact (G.lieCSubmodule hG).zero_mem
    · rintro ⟨hv,hl⟩ c _
      change v c ∈ (if c ∈ retainedLayerBonds S ΩD then G.lieCSubmodule hG else ⊥ : Submodule ℂ Mat)
      by_cases hc : c ∈ retainedLayerBonds S ΩD
      · rw [if_pos hc]
        exact hl c
      · rw [if_neg hc]
        exact (Submodule.mem_bot ℂ).2 (hv c hc)
  let M := Q[V].comp (complexCurrentTestField S U)
  have hM (v : W) : M v.val ∈ W := by
    obtain ⟨hs,hl⟩ := (hW v.val).1 v.property
    exact (hW _).2 ⟨retained_complex_average_supported hG ΩD hΩ hRM V (complexCurrentTestField S U v.val)
      (retained_complex_test_field_supported hG ΩD hΩ U hU v.val hs hl),
      hQ _ (complexCurrentTestField_mem S hG U hU _ hl)⟩
  let M' : Module.End ℂ W := (M.comp W.subtype).codRestrict W hM
  have hi : Function.Injective M' := by
    intro v z hz
    have he : M v.val = M z.val := congrArg Subtype.val hz
    exact Subtype.ext ((hLeft v.val).symm.trans ((congrArg T he).trans (hLeft z.val)))
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective.mp hi) (⟨ν,(hW ν).2 ⟨hν,hLie⟩⟩ : W)
  have he : M v.val = ν := congrArg Subtype.val hv
  have hTV : T ν = v.val := (congrArg T he).symm.trans (hLeft v.val)
  rw [hTV]
  exact (hW _).1 v.property

/-- The projected complex current equals the current on an inner domain
when the latter is critical against supported constraint variations. -/
theorem retained_complex_current_eq_on_domain (hG : G.LieInput) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (T : Module.End ℂ Rows) (A : Forms) :
    let V := AverageHolo.moveC U (aC S•A)
    let M := Q[V].comp (complexCurrentTestField S U)
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let J := current (aC S) hG V
    (∀ ν, M (T ν) = ν) → (∀ ν, T (M ν) = ν) →
    (∀ B : Forms, (∀ i x, B i x ∈ G.lieC) → ∀ c, Q[V] B c ∈ G.lieC) →
    (∀ B : Forms, P B = B → Q[V] B = 0 → pairForm1 (aC S) B J = 0) →
    P (retainedComplexCurrent S hG U T A) = P J := by
  intro V M P J hRight hLeft hQ hCrit
  let Jhat := retainedComplexCurrent S hG U T A
  let F := complexCurrentTestField S U
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro B
  let Δ := P B
  let u := T (Q[V] Δ)
  let b := F u
  have hΔ : P Δ = Δ := piF1_idem hG (S.ef ⁻¹' ΩD) B
  have hΔLie : ∀ i x, Δ i x ∈ G.lieC := QLieC.piF1_mem hG _ B
  have hν := retained_complex_average_supported hG ΩD hΩ hRM V Δ hΔ
  obtain ⟨hu,huLie⟩ := retained_complex_test_inverse_supported hG ΩD hΩ hRM U V hU T hLeft hQ
    (Q[V] Δ) hν (hQ Δ hΔLie)
  have hb : P b = b := retained_complex_test_field_supported hG ΩD hΩ U hU u hu huLie
  have hZero : Q[V] (Δ-b) = 0 := by
    have he : Q[V] b = Q[V] Δ := hRight (Q[V] Δ)
    rw [map_sub,he,sub_self]
  have hS : P (Δ-b) = Δ-b := by rw [map_sub,hΔ,hb]
  have h := hCrit (Δ-b) hS hZero
  change pairForm1 (aC S) (Δ-b) J = 0 at h
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at h
  have hPair : pairForm1 (aC S) Jhat Δ = pairForm1 (aC S) J Δ := by
    have he : pairForm1 (aC S) Jhat Δ = pairForm1 (aC S) J b :=
      retainedComplexCurrent_pair S hG U T A Δ hΔLie
    rw [he,pairForm1_symm (aC S) J b,← h,pairForm1_symm (aC S) Δ J]
  change pairForm1 (aC S) (P Jhat-P J) B = 0
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  exact (CriticalSequence.piF1_symm hG (S.ef ⁻¹' ΩD) (aC S) Jhat B).trans
    (hPair.trans (CriticalSequence.piF1_symm hG (S.ef ⁻¹' ΩD) (aC S) J B).symm)

end

end CoreLean.RetainedVariational

