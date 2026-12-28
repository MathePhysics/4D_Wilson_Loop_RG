module

public import CoreLean.WilsonLoop.Core.StepBoundaryPart
public import CoreLean.WilsonLoop.Core.StepInnerBackground

@[expose] public section

/-! # The exponent of the inner integral at a step

Core, `prop:inner-exponent` in the proof of `lem:step-term`: the exponent of the inner integral of a term is the sum of the potentials of the localised action
and of one further part, the sum of the parts of the second family, the weight, the terms of the operation, and the boundary and relic terms. At the variable
`A^in + A^out` it is a function of `A^out` and a sum of potentials of `A^in` over the domains which meet `Λ`.

* `IsExponentPart.of_sub`: the sum of four parts, for the exponent without the terms of the first family.
* `HistoryTests.BoundaryChangeStep.innerSet_eq`: the inner bonds in the two settings.
* `HistoryTests.BoundaryChangeStep.exponent_innerOuter_eq`: the exponent at `A^in + A^out`, in the form in which `prop:inner-background` uses it. -/

open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The further part of the exponent**: if an exponent is a first part and the sum of four functions on `𝒜`, each of which has potentials, then its difference
to the first part has the sum of these potentials. -/
theorem IsExponentPart.of_sub {S : SeqDom} {n : ℕ} {𝒜 : Set (Form1 N (nn (hS S) S.mT S.k n))} {κ ε₁ ε₂ ε₃ ε₄ : ℝ}
    {Θ E₀ E₁ E₂ E₃ E₄ : Form1 N (nn (hS S) S.mT S.k n) → ℂ} {V₁ V₂ V₃ V₄ : Finset (scaleGrid S n).Idx → Form1 N (nn (hS S) S.mT S.k n) → ℂ}
    (h₁ : IsExponentPart 𝒜 κ ε₁ E₁ V₁) (h₂ : IsExponentPart 𝒜 κ ε₂ E₂ V₂) (h₃ : IsExponentPart 𝒜 κ ε₃ E₃ V₃) (h₄ : IsExponentPart 𝒜 κ ε₄ E₄ V₄)
    (hΘ : ∀ A ∈ 𝒜, Θ A = E₀ A + (E₁ A + E₂ A + E₃ A + E₄ A)) :
    IsExponentPart 𝒜 κ (ε₁ + ε₂ + ε₃ + ε₄) (fun A => Θ A - E₀ A) fun Y A => V₁ Y A + V₂ Y A + V₃ Y A + V₄ Y A := by
  have h := ((h₁.add h₂).add h₃).add h₄
  exact ⟨fun A hA => (h.sum A hA).trans (by rw [hΘ A hA, add_sub_cancel_left]), h.bound, h.cont, h.congr⟩

omit [NeZero N] in
/-- The form of a function with values below `t` is a small field on its bonds. -/
theorem formOf_mem_smallFd {hG : G.LieInput} {S : SeqDom} {n L m : ℕ} [NeZero m] [NeZero (L * m)] (e : nn (hS S) S.mT S.k n = L * m)
    (T : Finset (Fin 4 × Site (L * m))) {B : T → LieSpace hG} {t : ℝ} (ht : 0 < t) (hB : ∀ b, ‖LieSpace.val (B b)‖ < t) :
    formOf (S := S) e T B ∈ SmallFd G (bondsOf (S := S) e T) t := by
  refine ⟨fun μ y => ?_, fun μ y hy => formOf_of_notMem (S := S) e B (b := (μ, y)) hy, fun μ y => ?_⟩
  · rw [formOf_apply (S := S) e B (μ, y)]
    exact lieForm_apply_mem B μ _
  · by_cases hy : (μ, y) ∈ bondsOf (S := S) e T
    · rw [formOf_of_mem (S := S) e B (b := (μ, y)) hy]
      exact hB _
    · rw [formOf_of_notMem (S := S) e B (b := (μ, y)) hy, norm_zero]
      exact ht

section Step

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}
  {S : H.BoundaryChangeStep eM₁ R₂ σ}

/-- **The inner bonds of a step in the two settings**, for a union `Λ'` of cubes of the sequence with the sites of `Λ`. -/
theorem HistoryTests.BoundaryChangeStep.innerSet_eq {Λ : Finset (C.r (n + 1) hk).Idx} {Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
    (hΛ : ∀ z : Site C.size, C.toScales.emb z ∈ gset S.seqDom (n + 1) Λ' ↔ z ∈ (C.r (n + 1) hk).unionSites Λ) :
    S.innerSet Λ = bStarΛ S.seqDom n (gset S.seqDom (n + 1) Λ') := by
  have h := (ℓ.step σ S.hLR).toDomainSeq.bondsOf_unitStarBondsIn hk ((C.r (n + 1) hk).unionSites Λ)
  rw [show (ℓ.step σ S.hLR).toDomainSeq.Ω (n + 1) = (C.r (n + 1) hk).unionSites σ.region from ℓ.step_Ω_succ σ S.hLR] at h
  refine Eq.trans h ?_
  have hp : ∀ y : Site (nn (hS S.seqDom) S.seqDom.mT S.seqDom.k n),
      levelPoint S.seqDom n y ∈ C.toScales.emb '' ((C.r (n + 1) hk).unionSites Λ : Set (Site C.size)) ↔
        levelPoint S.seqDom n y ∈ gset S.seqDom (n + 1) Λ' := fun y => by
    obtain ⟨z, rfl⟩ := Site.cast_surjective ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn (Nat.le_of_succ_le hk)) y
    rw [(ℓ.step σ S.hLR).toDomainSeq.levelPoint_cast (Nat.le_of_succ_le hk) z]
    exact C.toScales.emb_injective.mem_set_image.trans (hΛ _).symm
  ext b
  exact and_congr Iff.rfl (and_congr (hp _) (hp _))

variable {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}
  {𝔫 : FluctNums} (𝒱 : LAPots 𝔫 S.P.hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
  (𝒢 : StepGeometry S.P.hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀)

/-- **The exponent at `A^in + A^out`** (Core, `prop:inner-exponent`, `eq:inner-exponent`): `Θ(A^in + A^out) = Θ^out + ∑_Y 𝐕°(Y; A^in)`, the sum over the
domains which meet `Λ`, with the potentials at the field `A^in` cut to the domain. -/
theorem HistoryTests.BoundaryChangeStep.exponent_innerOuter_eq {Λ : Finset (C.r (n + 1) hk).Idx}
    {Λ₀ Λ' : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hargs : BgArgs 𝒢.OD 𝒞.T 𝒢.D.U) (hbs : 𝒢.bs = bStarO 𝒢.S n) (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ) (hΛ' : Λ' ⊆ Λ₀)
    {ein : nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n = C.L * C.cellNum (n + 1)}
    (hset : bondsOf (S := 𝒢.S) ein (σ.innerBonds Λ) = innerBonds 𝒢 Λ') (hout : bondsOf (S := 𝒢.S) ein (σ.outerBonds Λ) = bStarO 𝒢.S n \ innerBonds 𝒢 Λ')
    {tin tout ε : ℝ} (hεf : 0 < 𝔫.εf) (htin : 0 < tin) (htout : 0 < tout) (hin : 𝒞.g * tin ≤ 𝔫.εf) (hgout : 𝒞.g * tout ≤ 𝔫.εf)
    {Θ : 𝒢.Fld → ℂ} {V : Finset (scaleGrid 𝒢.S n).Idx → 𝒢.Fld → ℂ}
    (hp : IsExponentPart {A : 𝒢.Fld | 𝒢.IsRealField 𝒞.g 𝔫.εf A} κ ε
      (fun A => Θ A - ∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), (𝒱.Vb 𝒢 𝒞 Y).V A) V)
    {Aout : σ.outerBonds Λ → LieSpace S.P.hG} (hAout : ∀ b, ‖LieSpace.val (Aout b)‖ < tout) {X : σ.innerBonds Λ → LieSpace S.P.hG}
    (hX : ∀ b, ‖LieSpace.val (X b)‖ < tin) :
    Θ (formOf (S := 𝒢.S) ein (σ.innerBonds Λ) X + formOf (S := 𝒢.S) ein (σ.outerBonds Λ) Aout) =
      (∑ Y ∈ Finset.univ.filter (fun Y ↦ Meets Λ₀ Y ∧ Disjoint (gset 𝒢.S n Y) (gset 𝒢.S (n + 1) Λ')),
          bgPotential 𝒱 𝒢 𝒞 Y (formOf (S := 𝒢.S) ein (σ.outerBonds Λ) Aout) +
        ∑ Y ∈ (Cubes.domains (scaleCells 𝒢.S n)).filter (fun Y ↦ Disjoint (gset 𝒢.S n Y) (gset 𝒢.S (n + 1) Λ')),
          V Y (formOf (S := 𝒢.S) ein (σ.outerBonds Λ) Aout)) +
        ∑ Y ∈ Finset.univ.filter (Meets Λ'),
          (bgPotential 𝒱 𝒢 𝒞 Y (cut (S₀ 𝒢.S n (innerBonds 𝒢 Λ') Y) (formOf (S := 𝒢.S) ein (σ.innerBonds Λ) X) +
              formOf (S := 𝒢.S) ein (σ.outerBonds Λ) Aout) +
            V Y (cut (S₀ 𝒢.S n (innerBonds 𝒢 Λ') Y) (formOf (S := 𝒢.S) ein (σ.innerBonds Λ) X) + formOf (S := 𝒢.S) ein (σ.outerBonds Λ) Aout)) := by
  set A := formOf (S := 𝒢.S) ein (σ.innerBonds Λ) X with hA'
  set Ao := formOf (S := 𝒢.S) ein (σ.outerBonds Λ) Aout with hAo'
  have hA : A ∈ SmallFd G (innerBonds 𝒢 Λ') tin := hset ▸ formOf_mem_smallFd ein _ htin hX
  have hAo : Ao ∈ SmallFd G (bStarO 𝒢.S n \ innerBonds 𝒢 Λ') tout := hout ▸ formOf_mem_smallFd ein _ htout hAout
  have h1 := inner_exponent_sum (𝒱 := 𝒱) hargs hbs hΛ₀ hΛ' hεf htin hin hgout hAo hp hA
  rw [add_sub_cancel] at h1
  refine h1.trans (congrArg _ (Finset.sum_congr rfl fun Y hY => ?_))
  have hY' : Meets Λ' Y := (Finset.mem_filter.1 hY).2
  have hY₀ : Meets Λ₀ Y := ⟨hY'.1, hY'.2.mono (Set.inter_subset_inter_right _ (gset_mono hΛ'))⟩
  have hc : cut (S₀ 𝒢.S n (innerBonds 𝒢 Λ') Y) A ∈ SmallFd G (innerBonds 𝒢 Λ') tin := by
    refine ⟨fun μ y => ?_, fun μ y hy => ite_eq_right fun h => hy h.1, fun μ y => ?_⟩
    · unfold cut
      split_ifs
      exacts [hA.1 μ y, G.zero_mem_lie]
    · unfold cut
      split_ifs
      exacts [hA.2.2 μ y, norm_zero.trans_lt htin]
  have hr := isRealField_add hbs hεf hin hgout hAo hA
  have hrc := isRealField_add hbs hεf hin hgout hAo hc
  have hag : ∀ μ y, levelPoint 𝒢.S n y ∈ gset 𝒢.S n Y → levelPoint 𝒢.S n (y + unit _ μ) ∈ gset 𝒢.S n Y →
      (A + Ao) μ y = (cut (S₀ 𝒢.S n (innerBonds 𝒢 Λ') Y) A + Ao) μ y := fun μ y h1 h2 => by
    refine congrArg (· + Ao μ y) ?_
    unfold cut
    split_ifs with h
    · rfl
    · exact hA.2.1 μ y fun h' => h ⟨h', h1, h2⟩
  exact congrArg₂ (fun a b : ℂ => a + b)
    ((((𝒱.clauses 𝒢).1 𝒞 hargs).2.2 _ (yMeets_gset 𝒢.step.lt_k.le hΛ₀ hY₀) _ hr).2 _ hrc hag |>.1) (hp.congr Y hY'.1 _ hr _ hrc hag)

end Step

end WilsonLoop

end CoreLean

end
