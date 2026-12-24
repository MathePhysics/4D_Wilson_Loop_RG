module

public import CoreLean.ZoneFull
public import CoreLean.RetainedCriticalCurrentTorus

@[expose] public section

/-! # The supported problem on all the fine sites is the problem of the torus

BALABAN_CORE.tex (`7b1bc7ee4571`), the remark after `thm:support`: for `W = 𝕋` the statements on a support "are the
statements of the preceding subsections". On the support of all the fine sites the supported data fibre, regularity
class and critical configurations are those of the torus (`supportedFibre_univ_iff`, `supportedRegular_univ_iff`,
`supportedCritical_univ_iff`): every bond and every plaquette lies in the support, every bond of the layers is retained
(`retainedLayerBonds_univ`), and the current of the support is the current (`supportCurrent_univ`).
* `supportedFibre_univ_iff`, `supportedRegular_univ_iff`, `supportedCritical_univ_iff`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational WalkLocal LatticePaths RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (T : SeqDom)

omit [NeZero N] in
theorem supportedFibre_univ_iff (V : LBond T → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (U : Config N (SequenceAverages.N0 T)) :
    restrictSupport T (T.ef ⁻¹' univ) U ∈ SupportedDataFibre T (T.ef ⁻¹' univ) V ↔ ∀ c, layerData T U c = V c := by
  constructor
  · intro h c
    have := h c (retainedLayerBonds_univ T c)
    rwa [supportedConfigValue_univ] at this
  · intro h c _
    rw [supportedConfigValue_univ]; exact h c

omit [NeZero N] in
theorem supportedRegular_univ_iff (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α) (U : Config N (SequenceAverages.N0 T)) :
    SupportedRegularField T hG (T.ef ⁻¹' univ) (restrictSupport T (T.ef ⁻¹' univ) U) α ↔ RegularField T hG U α := by
  have hΩ : ∀ i x, x ∈ T.ef ⁻¹' univ ∩ T.toDomSeq.Ω i ↔ x ∈ T.ef ⁻¹' T.Ω i := fun i x => by
    show (True ∧ T.ef x ∈ T.Ω i) ↔ _
    rw [true_and]; rfl
  unfold SupportedRegularField
  rw [supportedConfigValue_univ]
  constructor
  · rintro ⟨hG', h⟩
    refine ⟨fun μ x => hG' ⟨(μ, x), ⟨mem_univ _, mem_univ _⟩⟩, fun i hi => ?_⟩
    obtain ⟨h1, h2⟩ := h i hi
    refine ⟨fun μ ν x _ hP => h1 μ ν x ?_, fun μ x hx hx' => ?_⟩
    · obtain ⟨p1, p2, p3, p4⟩ := hP
      exact ⟨(hΩ i _).2 p1, (hΩ i _).2 p2, (hΩ i _).2 p3, (hΩ i _).2 p4⟩
    · exact h2 μ x ((hΩ i _).2 hx) ((hΩ i _).2 hx') fun ν _ =>
        ⟨⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩, ⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩⟩
  · rintro ⟨hG', h⟩
    refine ⟨fun b => hG' b.val.1 b.val.2, fun i hi => ?_⟩
    obtain ⟨h1, h2⟩ := h i hi
    refine ⟨fun μ ν x hP => ?_, fun μ x hx hx' _ => h2 μ x ((hΩ i _).1 hx) ((hΩ i _).1 hx')⟩
    by_cases hμν : μ = ν
    · subst hμν
      have hp : plaq U μ μ x = 1 := LatticePaths.plaq_self μ x
      rw [hp, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    · obtain ⟨p1, p2, p3, p4⟩ := hP
      exact h1 μ ν x hμν ⟨(hΩ i _).1 p1, (hΩ i _).1 p2, (hΩ i _).1 p3, (hΩ i _).1 p4⟩

theorem supportedCritical_univ_iff (hG : G.LieInput) (U : Config N (SequenceAverages.N0 T)) :
    SupportedCriticalField T hG (T.ef ⁻¹' univ) (restrictSupport T (T.ef ⁻¹' univ) U) ↔ CriticalField T hG U := by
  unfold SupportedCriticalField CriticalField
  rw [supportedConfigValue_univ, preimage_univ]
  dsimp only
  rw [supportCurrent_univ]
  constructor
  · intro h A hA hQ
    exact h A hA (fun μ x hx => absurd ⟨mem_univ _, mem_univ _⟩ hx) fun c _ => congrFun hQ c
  · intro h A hA _ hQ
    exact h A hA (funext fun c => hQ c (by rw [← preimage_univ (f := T.ef)]; exact retainedLayerBonds_univ T c))

end RetainedSmallField
end CoreLean

end
