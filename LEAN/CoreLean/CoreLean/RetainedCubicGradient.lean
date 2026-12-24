module

public import CoreLean.CubicNorms
public import CoreLean.PairConcrete
public import CoreLean.SeqDomFine
public import CoreLean.RetainedLandauDivergenceInverse

@[expose] public section

/-! The cubic-gradient bound at the retained fine and layer spacings. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceAverages PairConcrete SequenceOperators
  SFBounds WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

private theorem retained_cubic_value_norm (S : SeqDom) (α : ℤ) {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → Site (SequenceAverages.N0 S) → Mat) :
    S.toDomSeq.wnorm (a0 S) α f = landauValueNorm (fun _ => 1) (α : ℝ) f := by
  have h (i : ι) (x : Site (SequenceAverages.N0 S)) :
      S.toDomSeq.spacing (a0 S) (S.toDomSeq.sc x)^(-α) * ‖f i x‖ =
        landauSiteWeight (fun _ => 1) x * vectorBlockSpacing S x^(-(α : ℝ)) * ‖f i x‖ := by
    rw [← Int.cast_neg,Real.rpow_intCast]
    simp only [Blocks.DomSeq.spacing,toDomSeq_L,vectorBlockSpacing,mul_comm (a0 S),
      landauSiteWeight,one_mul]
  refine le_antisymm (S.toDomSeq.wnorm_le _ _ _ fun i x => ?_) (landauValueNorm_le _ _ _ fun i x => ?_)
  · rw [h]
    exact landauValue_sample_le _ _ f i x
  · rw [← h]
    exact S.toDomSeq.le_wnorm _ _ f i x

/-- The cubic norm and the Landau order-star norm have the same
physical spacing and the same first differences. -/
theorem retained_cubic_field_norm (S : SeqDom) (U : Cfg[S]) (A : Form1 N (SequenceAverages.N0 S)) :
    S.toDomSeq.normStar (aC S) U A = landauFieldNorm U (fun _ => 1) A := by
  have hη : ‖aC S‖ = a0 S := Complex.norm_of_nonneg (a0_pos S).le
  simp only [Blocks.DomSeq.normStar,hη,landauFieldNorm,retained_cubic_value_norm,Int.cast_neg,Int.cast_one,
    Int.cast_ofNat]

/-- Every corner of an incident plaquette at a retained bond lies in
the one-step collar of the Dirichlet domain. -/
theorem retained_cubic_stencil_nearD (S : SeqDom) {D : Set (Site (SequenceAverages.N0 S))}
    {μ ν : Fin 4} {x y z : Site (SequenceAverages.N0 S)}
    (hx : x ∈ bondsOf D μ) (hy : y ∈ ({x,x - unit _ ν} : Finset (Site (SequenceAverages.N0 S))))
    (hz : z ∈ ({y,y + unit _ ν,y + unit _ μ,y + unit _ ν + unit _ μ} : Finset (Site (SequenceAverages.N0 S)))) :
    z ∈ nearD S D := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hy hz
  rcases hy with hy | hy
  · subst y
    rcases hz with hz | hz | hz | hz
    · subst z; exact mem_nearD_of_mem hx.1
    · subst z; exact ⟨x,hx.1,dinf_add_unit x ν⟩
    · subst z; exact mem_nearD_of_mem hx.2
    · subst z
      rw [add_right_comm x (unit _ ν) (unit _ μ)]
      exact ⟨x + unit _ μ,hx.2,dinf_add_unit _ ν⟩
  · subst y
    rcases hz with hz | hz | hz | hz
    · subst z; exact ⟨x,hx.1,dinf_sub_unit x ν⟩
    · subst z
      rw [sub_add_cancel]
      exact mem_nearD_of_mem hx.1
    · subst z
      rw [show x - unit _ ν + unit _ μ = x + unit _ μ - unit _ ν by abel]
      exact ⟨x + unit _ μ,hx.2,dinf_sub_unit _ ν⟩
    · subst z
      rw [sub_add_cancel]
      exact mem_nearD_of_mem hx.2

/-- The actual cubic action gradient is entire and obeys the retained order minus three bound. -/
theorem retained_cubic_gradient (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (U : Cfg[S]) (hU : ∀ μ x, U μ x ∈ G.complexified)
    {ε : ℝ} (hε : 0 ≤ ε) (hLε : (S.L : ℝ) ^ 2 * ε ≤ (48 * Real.sqrt N)⁻¹)
    (hP : ∀ j ≤ S.k, PlaqBound U (S.ef ⁻¹' S.Ω j) (ε * (a0 S / sp S.L S.k j) ^ 2))
    (hTr : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    (∀ A : lieForms hG, AnalyticAt ℂ (fun B : lieForms hG => N0 (aC S) hG U B.val) A) ∧
      ∀ A : lieForms hG, S.toDomSeq.normStar (aC S) U A.val ≤ (48 * Real.sqrt N)⁻¹ / (2 * S.L) →
        S.toDomSeq.wnorm (a0 S) (-3) (N0 (aC S) hG U A.val) ≤
          4 * (56 * Real.sqrt N * (S.L : ℝ) ^ 3 + 72 * (S.L : ℝ) ^ 3 +
            6 * (1024 * N) * (S.L : ℝ) ^ 4) * S.toDomSeq.normStar (aC S) U A.val ^ 2 := by
  refine ⟨analyticAt_N0 (aC S) hG (aC_ne S) hU, fun A hA => ?_⟩
  have hη : ‖aC S‖ = a0 S := Complex.norm_of_nonneg (a0_pos S).le
  have hspace (j : ℕ) : S.toDomSeq.spacing ‖aC S‖ j = sp S.L S.k j := by
    simp only [hη, Blocks.DomSeq.spacing, toDomSeq_L, sp, a0]
  have hRM' : 1 ≤ S.toDomSeq.RM := by
    rw [toDomSeq_RM]
    exact_mod_cast (show 1 ≤ S.R * S.L ^ S.mM by have := S.three_le_L; omega)
  have hb := S.toDomSeq.cubic_gradient (aC S) hG (aC_ne S) hRM' U hU hε
    (by simpa only [one_div, toDomSeq_L] using hLε) ?_ hTr A.val A.property
    (by simpa only [one_div, toDomSeq_L] using hA)
  · rw [hη, toDomSeq_L] at hb
    refine hb.trans ?_
    gcongr
    norm_num
  · intro j ν μ x hc
    by_cases hj : j ≤ S.k
    · rw [hspace, hη]
      apply plaqBound_all (by positivity) (hP j hj) ν μ x
      exact ⟨hc x (by simp), hc _ (by simp), hc _ (by simp), hc _ (by simp)⟩
    · have hx := hc x (by simp)
      change S.ef x ∈ S.Ω j at hx
      rw [S.Ω_top j (by omega)] at hx
      exact hx.elim

/-- Order minus three on the retained fine bonds, using only the
plaquettes in the one-step regularity collar. -/
theorem retained_cubic_gradient_regional (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set (Site (SequenceAverages.N0 S))) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg[S]) (hU : ∀ μ x, U μ x ∈ G.complexified)
    {ε : ℝ} (hε : 0 ≤ ε) (hLε : (S.L : ℝ)^2 * ε ≤ (48 * Real.sqrt N)⁻¹)
    (hP : ∀ j ≤ S.k, PlaqBound U (S.toDomSeq.Ω j ∩ nearD S D)
      (ε * (a0 S / sp S.L S.k j)^2))
    (hTr : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (A : lieForms hG) (hA : landauFieldNorm U (fun _ => 1) A.val ≤ (48 * Real.sqrt N)⁻¹ / (2 * S.L)) :
    landauValueNorm (fun _ => 1) (-3) (piF1 hG D (N0 (aC S) hG U A.val)) ≤
      4 * (56 * Real.sqrt N * (S.L : ℝ)^3 + 72 * (S.L : ℝ)^3 + 6 * (1024 * N) * (S.L : ℝ)^4) *
        landauFieldNorm U (fun _ => 1) A.val^2 := by
  let a := aC S
  let Y := N0 a hG U A.val
  have hη : ‖a‖ = a0 S := Complex.norm_of_nonneg (a0_pos S).le
  have hspace (j : ℕ) : S.toDomSeq.spacing ‖a‖ j = sp S.L S.k j := by
    simp only [hη,Blocks.DomSeq.spacing,toDomSeq_L,sp,a0]
  have hRM' : 1 ≤ S.toDomSeq.RM := by
    rw [toDomSeq_RM]
    exact_mod_cast (show 1 ≤ S.R * S.L^S.mM from (Nat.succ_le_of_lt S.Lpos).trans hRM)
  have hA' : S.toDomSeq.normStar a U A.val ≤ 1 / (48 * Real.sqrt N) / (2 * S.toDomSeq.L) := by
    simpa only [a,retained_cubic_field_norm,toDomSeq_L,one_div] using hA
  apply landauValueNorm_le
  intro i x
  change 1 * vectorBlockSpacing S x^(-(-3 : ℝ)) * ‖piF1 hG D Y i x‖ ≤ _
  rw [one_mul,neg_neg,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  by_cases hx : x ∈ bondsOf D i
  · have hProj : piF1 hG D Y i x = Y i x := by
      change (bondsOf D i).indicator (fun z => piProj hG (Y i z)) x = Y i x
      rw [Set.indicator_of_mem hx]
      exact RelativeAverage.piProj_self hG (N0_mem a hG hU A.property i x)
    rw [hProj]
    have hloc := S.toDomSeq.cubic_gradient_at a hG (aC_ne S) hRM' U hU hε
      (by simpa only [one_div,toDomSeq_L] using hLε) hTr A.val A.property hA' i x
      (fun ν _ y hy hc => by
        let j := S.toDomSeq.sc x - 1
        have hj : j ≤ S.k := (Nat.sub_le _ _).trans (S.toDomSeq.sc_le x)
        rw [hspace j,hη]
        apply plaqBound_all (by positivity) (hP j hj) ν i y
        have hCorner (z : Site (SequenceAverages.N0 S))
            (hz : z ∈ ({y,y + unit _ ν,y + unit _ i,y + unit _ ν + unit _ i} : Finset _)) :
            z ∈ S.toDomSeq.Ω j ∩ nearD S D := ⟨hc z hz,retained_cubic_stencil_nearD S hx hy hz⟩
        exact ⟨hCorner y (by simp),hCorner _ (by simp),hCorner _ (by simp),hCorner _ (by simp)⟩)
    have hSp : S.toDomSeq.spacing ‖a‖ (S.toDomSeq.sc x) = vectorBlockSpacing S x := by
      rw [hη,Blocks.DomSeq.spacing,toDomSeq_L]
      exact mul_comm _ _
    rw [hSp,toDomSeq_L,retained_cubic_field_norm] at hloc
    exact hloc.trans (by gcongr <;> norm_num)
  · have hProj : piF1 hG D Y i x = 0 := by
      simp [piF1,Set.indicator_apply,hx]
    rw [hProj,norm_zero,mul_zero]
    positivity

end

end CoreLean.RetainedVariational
