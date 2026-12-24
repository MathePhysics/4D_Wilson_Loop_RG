module

public import CoreLean.WalkVectorDirichletHolderOriginal

@[expose] public section

/-! Input transport and cutoff identities for source Hölder estimates. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SequenceOperators CompressedInverse VecUnits Transports
  SFBox SFBox.SeqDomBox
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- The physical source product rule, for either sign, with the slope
and the transported input grouped into the existing source `muSrc`. -/
theorem vector_signed_source_cutoff_leibniz (U : Config N (SequenceAverages.N0 S))
    (a : ℂ) (d : Bool) (ν : Fin 4) (h : Fine → ℝ) (J : Forms) :
    HL h (vectorSignedDiff d a U ν J) =
      vectorSignedDiff d a U ν (HL h J) - a⁻¹ • muSrc d U ν h J := by
  funext i x
  simp only [vectorSignedDiff_scale, D1L_apply, HL_apply, Pi.smul_apply, Pi.sub_apply]
  change (h x : ℂ) • (a⁻¹ • Dd d U ν (J i) x) =
    a⁻¹ • Dd d U ν (hmul h (J i)) x - a⁻¹ • (muSrc d U ν h J) i x
  rw [smul_comm (h x : ℂ) a⁻¹]
  change a⁻¹ • (hmul h (Dd d U ν (J i)) x) = _
  rw [hmul_Dd, Pi.sub_apply, smul_sub]
  rfl

/-- A signed source difference only reads agreeing links after the retained
bond projection. The source itself may have values outside the domain. -/
theorem piF1_signed_source_frame_eq {G : GaugeGroup N} (hG : G.LieInput)
    {D : Set Fine} {U V : Config N (SequenceAverages.N0 S)}
    (hUV : ∀ ν x, x ∈ nearD S D → U ν x = V ν x)
    (d : Bool) (a : ℂ) (ν : Fin 4) (J : Forms) :
    piF1 hG D (vectorSignedDiff d a U ν J) =
      piF1 hG D (vectorSignedDiff d a V ν J) := by
  funext i x
  by_cases hx : x ∈ bondsOf D i
  · rw [piF1_apply_mem S hG _ hx.1 hx.2, piF1_apply_mem S hG _ hx.1 hx.2]
    apply congrArg (piProj hG)
    rw [vectorSignedDiff_apply, vectorSignedDiff_apply]
    cases d
    · have hNear : x - unit _ ν ∈ nearD S D := by
        refine ⟨x, hx.1, ?_⟩
        have h := SFBounds.dinf_add_unit' S (x - unit (SequenceAverages.N0 S) ν) ν
        rwa [sub_add_cancel, Blocks.dinf_comm] at h
      change a⁻¹ • (Ad (U ν (x - unit _ ν))⁻¹ (J i (x - unit _ ν)) - J i x) =
        a⁻¹ • (Ad (V ν (x - unit _ ν))⁻¹ (J i (x - unit _ ν)) - J i x)
      rw [hUV ν _ hNear]
    · change Dfw a U ν (J i) x = Dfw a V ν (J i) x
      simp only [Dfw, hUV ν x (mem_nearD_of_mem hx.1)]
  · change (bondsOf D i).indicator
        (fun z => piProj hG (vectorSignedDiff d a U ν J i z)) x =
      (bondsOf D i).indicator (fun z => piProj hG (vectorSignedDiff d a V ν J i z)) x
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

omit [NeZero N] in
/-- Scaling a Hölder test by a complex constant scales its transported
Hölder seminorm by at most the norm of that constant. -/
theorem holderNorm_const_smul_le (U : Config N (SequenceAverages.N0 S))
    (j : ℕ) (β : ℝ) (c : ℂ) (f : Fine → Mat) :
    holderNorm S.L j U β (fun (_ : Unit) x => c • f x) ≤
      ‖c‖ * holderNorm S.L j U β (fun (_ : Unit) x => f x) := by
  refine (holderNorm_le_iff (mul_nonneg (norm_nonneg _) holderNorm_nonneg)).2 ?_
  intro _ x x' γ hne hd hγ
  have he : Ad (U.hol γ) (c • f x') - c • f x = c • (Ad (U.hol γ) (f x') - f x) := by
    rw [Ad_smul, smul_sub]
  rw [he, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_holderNorm (L := S.L) (j := j) (U := U)
    (β := β) (f := fun (_ : Unit) x => f x) () hne hd hγ) (norm_nonneg _)
-- Transport comparison at the centre scale uses only the bonds of the shortest path.
/-- The positive-scale comparison for a scalar test field supported in the
enlarged block, with the unitary gauge transports as reference. -/
theorem cutoff_holder_frame_positive {D : Set Fine} (hW : WideDom S D)
    (hRM : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {X : Fin 4 → Fine → Mat} {α : ℝ} (hX : RegField S X α)
    (hα₀ : 0 ≤ α) (hα : 32 * S.L * α ≤ 1)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → Matˣ)
    (hu : ∀ x, (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUV : ∀ μ x, x ∈ nearD S D → U μ x = ((cfgX X).gauge u) μ x)
    (y : Bp S) (hPos : 1 ≤ S.toDomSeq.sc y.1) {β F : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (f : Fine → Mat)
    (hsupp : ∀ x, S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → f x = 0)
    (hF : ∀ x, ‖f x‖ ≤ F) :
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => f x) ≤
    holderNorm S.L (S.toDomSeq.sc y.1)
      ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 S)).gauge u) β (fun (_ : Unit) x => f x) +
        12 * S.L * α * F := by
  refine holderNorm_cmp_end S hX hα₀ hα hRM (S.toDomSeq.sc_le y.1) U u hu hβ₀ hβ₁ f hF ?_
  intro x x' γ _ hd hγ hNZ
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL : (0 : ℝ) ≤ S.L := by positivity
    linarith only [hRM, hL]
  have hy : S.ef y.1 ∈ S.Ω (S.toDomSeq.sc y.1) :=
    S.mem_toDomSeq_Ω.mp ((S.toDomSeq.mem_iff _ _).2 le_rfl)
  have hx' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 :=
    lt_of_not_ge (fun h => hNZ (hsupp x' h))
  refine ⟨?_, y.1, hy, hx'.le⟩
  intro b hb
  have ht := between_of_shortest hγ b hb
  have hnear (z : Fine) (h : Blocks.d1 x z + Blocks.d1 z x' = Blocks.d1 x x') : z ∈ nearD S D := by
    apply mem_nearD_of_mem
    apply positive_scale_holder_sites_retained hW hRM' y hPos
    have h₁ := Blocks.dinf_triangle z x' y.1
    have h₂ := Blocks.dinf_le_d1 z x'
    omega
  have hs := hnear b.site ht.1
  have he := hnear b.plus ht.2
  rcases b with ⟨z, ν, d⟩
  cases d
  · change z - unit _ ν ∈ nearD S D at he
    simp only [Config.val, Bool.false_eq_true, ite_false, hUV ν _ he]
  · change z ∈ nearD S D at hs
    simp only [Config.val, ite_true, hUV ν _ hs]

end WalkLocal
end CoreLean

