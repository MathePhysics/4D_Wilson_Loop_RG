module

public import CoreLean.RetainedBackgroundFieldStatement
public import CoreLean.SFGeometry

@[expose] public section

/-! Summation of the background-field derivative over layer bonds. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths WalkLocal
  SmallFieldBlocks Blocks BlockFormDirichlet.LayerBump SFBounds PairConcrete Transports RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local instance backgroundDirectionDecEq (T : SeqDom) : DecidableEq (LBond T) := Classical.decEq _
local notation "singleDirection" => Pi.single (M := fun _ : LBond S => Mat)

private theorem background_start_scale_of_layer (S : SeqDom) (c : LBond S)
    (j : ℕ) (hj : c.val.2.1 ∈ S.Γ j) :
    S.toDomSeq.sc (initialFine S c) = j := by
  let x := initialFine S c
  have hx : S.ef x = c.val.2.1 := ef_initialFine S c
  have hIn : x ∈ S.toDomSeq.Ω j := S.mem_toDomSeq_Ω.mpr (hx ▸ hj.1.1)
  have hOut : x ∉ S.toDomSeq.Ω (j + 1) := fun h => hj.2 (hx ▸ S.mem_toDomSeq_Ω.mp h)
  change S.toDomSeq.sc x = j
  exact le_antisymm (by by_contra! h; exact hOut ((S.toDomSeq.mem_iff x (j + 1)).mpr (by omega)))
    ((S.toDomSeq.mem_iff x j).mp hIn)

private theorem background_start_layer (S : SeqDom) (hRM : S.L ≤ S.R * S.L ^ S.mM) (c : LBond S) :
    c.val.2.1 ∈ S.Γ c.scale ∨ (1 ≤ c.scale ∧ c.val.2.1 ∈ S.Γ (c.scale - 1)) := by
  let j := c.scale
  let y := c.val.2.1
  let i := c.val.2.2
  have hj : j ≤ S.k := c.property.1
  have hy : y ∈ S.TL j := c.property.2.1
  have hyOut : y ∉ S.Ω (j + 1) := c.property.2.2.2.1
  by_cases h₀ : j = 0
  · left
    change y ∈ S.Γ j
    exact ⟨⟨by rw [h₀, S.Ω_zero]; trivial, hy⟩, hyOut⟩
  have hj₀ : 1 ≤ j := by omega
  have hEnds : y ∈ S.Ω j ∨ S.bend j y i ∈ S.Ω j := by
    rw [SFBounds.bend_eq_step]
    exact c.property.2.2.1
  have hEnd : S.bend j y i ∉ S.Ω (j + 1) := by
    rw [SFBounds.bend_eq_step]
    exact c.property.2.2.2.2
  have hd : ‖y - S.bend j y i‖ ≤ sp S.L S.k j := by rw [← dist_eq_norm]; exact S.dist_bend _ _ _
  rcases S.layer_bond_ends hRM hj₀ hj hy (S.bend_mem hy i) hd hEnds hyOut hEnd y (Set.mem_insert _ _) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hj₀, h⟩

/-- A first endpoint belongs to the determining set. Its layer bond
has that determining scale or the next scale. -/
theorem retained_background_start (S : SeqDom) (hRM : S.L ≤ S.R * S.L ^ S.mM) (c : LBond S) :
    initialFine S c ∈ detB S.toDomSeq ∧
      (c.scale = S.toDomSeq.sc (initialFine S c) ∨ c.scale = S.toDomSeq.sc (initialFine S c) + 1) := by
  let x := initialFine S c
  have hx : S.ef x = c.val.2.1 := ef_initialFine S c
  have hMem (j : ℕ) (hj : j ≤ S.k) (hΓ : c.val.2.1 ∈ S.Γ j) : x ∈ detB S.toDomSeq := by
    apply (S.mem_detB_iff x).mpr
    refine S.mem_BF.mpr ⟨j, hj, ?_⟩
    rwa [hx]
  rcases background_start_layer S hRM c with h | ⟨h₀, h⟩
  · exact ⟨hMem _ c.property.1 h, Or.inl (background_start_scale_of_layer S c _ h).symm⟩
  · refine ⟨hMem _ ((Nat.sub_le _ _).trans c.property.1) h, Or.inr ?_⟩
    rw [background_start_scale_of_layer S c _ h, Nat.sub_add_cancel h₀]

private def background_start_embedding (S : SeqDom) (hRM : S.L ≤ S.R * S.L ^ S.mM) :
    LBond S ↪ (Bp S × (Bool × Fin 4)) where
  toFun c := (⟨initialFine S c, (retained_background_start S hRM c).1⟩,
    decide (c.scale = S.toDomSeq.sc (initialFine S c)), c.val.2.2)
  inj' := by
    intro c c' h
    have hx : initialFine S c = initialFine S c' := congrArg (fun a => a.1.val) h
    have hy : c.val.2.1 = c'.val.2.1 := by
      rw [← ef_initialFine S c, ← ef_initialFine S c', hx]
    have hdir : c.val.2.2 = c'.val.2.2 := congrArg (fun a => a.2.2) h
    have hTag : decide (c.scale = S.toDomSeq.sc (initialFine S c)) =
        decide (c'.scale = S.toDomSeq.sc (initialFine S c)) := by
      have hT := congrArg (fun a => a.2.1) h
      simpa only [← hx] using hT
    have hScale₁ := (retained_background_start S hRM c).2
    have hScale₂ := (retained_background_start S hRM c').2
    rw [← hx] at hScale₂
    have he : c.scale = c'.scale := by
      rcases hScale₁ with h₁ | h₁ <;> rcases hScale₂ with h₂ | h₂
      · exact h₁.trans h₂.symm
      · simp [h₁, h₂] at hTag
      · simp [h₁, h₂] at hTag
      · exact h₁.trans h₂.symm
    apply Subtype.ext
    exact Prod.ext he (Prod.ext hy hdir)

/-- The closest first endpoint among the specified layer bonds. -/
def retainedDirectionDistance (S : SeqDom) (s : Finset (LBond S))
    (y : Site (SequenceAverages.N0 S)) : ℝ :=
  sInf ((fun c : LBond S => S.dF y (initialFine S c)) '' (↑s : Set (LBond S)))

theorem retained_direction_distance_le (S : SeqDom) (s : Finset (LBond S))
    (y : Site (SequenceAverages.N0 S)) {c : LBond S} (hc : c ∈ s) :
    retainedDirectionDistance S s y ≤ S.dF y (initialFine S c) :=
  csInf_le (s.finite_toSet.image _).bddBelow ⟨c, hc, rfl⟩

/-- There are at most eight positive layer bonds for each first
endpoint, so the determining-set summation applies to their union. -/
theorem retained_background_bond_summation (S : SeqDom) {δ : ℝ} (hδ : 0 < δ)
    (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hSum : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (s : Finset (LBond S)) (y : Bp S) :
    ∑ c ∈ s, Real.exp (-δ * S.dF y.val (initialFine S c)) ≤
      8 * (S.toContSeq).c1 (1 / 2) δ *
        Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val) := by
  classical
  let e := background_start_embedding S hRM
  let f (z : Bp S × (Bool × Fin 4)) := Real.exp (-(δ / 2) * S.dF y.val z.1.val)
  let w := Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val)
  have hEach (c : LBond S) (hc : c ∈ s) :
      Real.exp (-δ * S.dF y.val (initialFine S c)) ≤ w * f (e c) := by
    dsimp only [w, f]
    have hDist := retained_direction_distance_le S s y.val hc
    rw [← Real.exp_add, Real.exp_le_exp]
    change -δ * S.dF y.val (initialFine S c) ≤
      -(δ / 2) * retainedDirectionDistance S s y.val + -(δ / 2) * S.dF y.val (initialFine S c)
    have hHalf := mul_le_mul_of_nonneg_left hDist (half_pos hδ).le
    linarith only [hHalf]
  have hS : ∑ z : Bp S, Real.exp (-(δ / 2) * S.dF y.val z.val) ≤ (S.toContSeq).c1 (1 / 2) δ := by
    have h := S.summation_fine (by norm_num : 0 < (1 / 2 : ℝ)) hδ hSum y.property
    rw [← Finset.sum_coe_sort (detB S.toDomSeq)] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl (fun _ _ => ?_)) h
    congr 1
    ring
  have hFull : ∑ z : Bp S × (Bool × Fin 4), f z ≤ 8 * (S.toContSeq).c1 (1 / 2) δ := by
    rw [Fintype.sum_prod_type]
    simp only [f, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hS (by norm_num)
  calc
    _ ≤ ∑ c ∈ s, w * f (e c) := Finset.sum_le_sum hEach
    _ = w * ∑ z ∈ s.map e, f z := by rw [Finset.mul_sum, Finset.sum_map]
    _ ≤ w * ∑ z : Bp S × (Bool × Fin 4), f z := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le))
      (Real.exp_pos _).le
    _ ≤ w * (8 * (S.toContSeq).c1 (1 / 2) δ) := mul_le_mul_of_nonneg_left hFull (Real.exp_pos _).le
    _ = _ := mul_comm _ _

theorem retained_background_direction_single_sum (s : Finset (LBond S)) (b : LBond S → Mat)
    (hs : ∀ c ∉ s, b c = 0) :
    b = ∑ c ∈ s, singleDirection c (b c) := by
  classical
  funext c
  rw [Finset.sum_apply]
  by_cases hc : c ∈ s
  · rw [Finset.sum_eq_single_of_mem c hc]
    · rw [Pi.single_eq_same]
    · intro d _ hd
      rw [Pi.single_eq_of_ne hd.symm]
  · rw [hs c hc]
    exact (Finset.sum_eq_zero (fun d hd => Pi.single_eq_of_ne (M := fun _ : LBond S => Mat)
      (ne_of_mem_of_not_mem hd hc).symm (b d))).symm

private theorem background_direction_norm_single (c : LBond S) (b : LBond S → Mat) :
    ‖singleDirection c (b c)‖ ≤ ‖b‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg b)).2 ?_
  intro d
  by_cases hd : d = c
  · subst d
    rw [Pi.single_eq_same]
    exact norm_le_pi_norm b c
  · rw [Pi.single_eq_of_ne hd, norm_zero]
    exact norm_nonneg _

/-- The unweighted derivative in a direction is controlled by the
same physical first differences as each single-bond derivative. -/
theorem retained_background_direction_values {G : GaugeGroup N}
    (U : Cfg) {δ βb B₆ B₆' : ℝ} (hδ : 0 < δ) (hB₆ : 0 ≤ B₆)
    (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hSum : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (D : (LBond S → Mat) →L[ℂ] Forms)
    (hSingle : ∀ c : LBond S, ∀ A ∈ G.lieC,
      RetainedBackgroundDerivativeBounds U c δ βb B₆ B₆' ‖singleDirection c A‖ (D (singleDirection c A)))
    (s : Finset (LBond S)) (b : LBond S → Mat) (hb : ∀ c, b c ∈ G.lieC) (hs : ∀ c ∉ s, b c = 0)
    (y : Bp S) (x : Fine) (hx : bc S.toDomSeq x = y.val) :
    let a := sp S.L S.k (S.toDomSeq.sc y.val)
    a * ‖fun i => D b i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U (D b) i x‖ ≤
      (8 * B₆ * (S.toContSeq).c1 (1 / 2) δ) *
        Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val) * ‖b‖ := by
  intro a
  let K (c : LBond S) := D (singleDirection c (b c))
  let F (c : LBond S) : Fin 4 → Mat := fun i => K c i x
  let H (c : LBond S) : Fin 4 × Fin 4 → Mat := fun i => retainedBackgroundGradient U (K c) i x
  have ha : 0 ≤ a := (Lattices.sp_pos S.Lpos _).le
  have hK : D b = ∑ c ∈ s, K c := by
    simpa only [K, map_sum] using congrArg D (retained_background_direction_single_sum s b hs)
  have hF : (fun i => D b i x) = ∑ c ∈ s, F c := by
    rw [hK]
    funext i
    simp only [F, Finset.sum_apply]
  have hH : (fun i => retainedBackgroundGradient U (D b) i x) = ∑ c ∈ s, H c := by
    rw [hK]
    funext i
    simp only [H, Finset.sum_apply, retainedBackgroundGradient]
    simpa only [Finset.sum_apply] using congrFun (SFBounds.Dfw_sum S (aC S) U i.1 s (fun c => K c i.2)) x
  have hOne (c : LBond S) :
      a * ‖F c‖ + a^2 * ‖H c‖ ≤ B₆ * Real.exp (-δ * S.dF y.val (initialFine S c)) * ‖b‖ := by
    have h := ((hSingle c (b c) (hb c)) y).1 x hx
    exact h.1.trans (mul_le_mul_of_nonneg_left (background_direction_norm_single c b)
      (mul_nonneg hB₆ (Real.exp_pos _).le))
  calc
    _ ≤ a * (∑ c ∈ s, ‖F c‖) + a^2 * (∑ c ∈ s, ‖H c‖) := by
      rw [hF, hH]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha)
        (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _))
    _ = ∑ c ∈ s, (a * ‖F c‖ + a^2 * ‖H c‖) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ c ∈ s, (B₆ * Real.exp (-δ * S.dF y.val (initialFine S c)) * ‖b‖) :=
      Finset.sum_le_sum (fun c _ => hOne c)
    _ = B₆ * (∑ c ∈ s, Real.exp (-δ * S.dF y.val (initialFine S c))) * ‖b‖ := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ B₆ * (8 * (S.toContSeq).c1 (1 / 2) δ *
        Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val)) * ‖b‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (retained_background_bond_summation S hδ hRM hSum s y) hB₆)
        (norm_nonneg b)
    _ = _ := by ring

/-- The determining sites whose cutoffs contain either site of a pair. -/
def retainedDirectionCover (S : SeqDom) (x x' : Site (SequenceAverages.N0 S)) :
    Finset (Site (SequenceAverages.N0 S)) := by
  classical
  exact S.toDomSeq.B.filter fun y =>
    Blocks.dinf x y < S.L ^ S.toDomSeq.sc y ∨ Blocks.dinf x' y < S.L ^ S.toDomSeq.sc y

/-- The least distance from any determining site in the two-point cover
to a first endpoint in the support of the direction. -/
def retainedDirectionPairDistance (S : SeqDom) (s : Finset (LBond S))
    (x x' : Site (SequenceAverages.N0 S)) : ℝ :=
  sInf ((retainedDirectionDistance S s) '' (↑(retainedDirectionCover S x x') : Set (Site (SequenceAverages.N0 S))))

private theorem background_cover_bounds (hRM : (S.L : ℝ) ^ 2 ≤ S.toDomSeq.RM)
    (x x' : Fine) :
    (retainedDirectionCover S x x').card ≤ 96 ∧
    (∀ y ∈ retainedDirectionCover S x x', y ∈ detB S.toDomSeq) ∧
    ∑ y ∈ retainedDirectionCover S x x', S.toDomSeq.zeta y x = 1 ∧
    ∑ y ∈ retainedDirectionCover S x x', S.toDomSeq.zeta y x' = 1 := by
  classical
  let T := S.toDomSeq
  let A := retainedDirectionCover S x x'
  obtain ⟨_, hZero, hOne, hCount, _⟩ := T.block_partition hRM
  have hUnion : A = (T.B.filter fun y => Blocks.dinf x y < S.L ^ T.sc y) ∪
      (T.B.filter fun y => Blocks.dinf x' y < S.L ^ T.sc y) := by
    ext y
    simp only [A, T, retainedDirectionCover, Finset.mem_filter, Finset.mem_union, and_or_left]
  have hCard : A.card ≤ 96 := by
    rw [hUnion]
    exact (Finset.card_union_le _ _).trans (add_le_add (hCount x) (hCount x'))
  have hB (y : Fine) (hy : y ∈ A) : y ∈ T.B := (Finset.mem_filter.mp hy).1
  have hDet (y : Fine) (hy : y ∈ A) : y ∈ detB T :=
    (S.mem_detB_iff_inLat y).2 (Finset.mem_filter.mp (hB y hy)).2
  have hSum (z : Fine) (hz : z = x ∨ z = x') : ∑ y ∈ A, T.zeta y z = 1 := by
    rw [Finset.sum_subset hB]
    · exact hOne z
    · intro y hy hy'
      apply hZero
      by_contra! hn
      apply hy'
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hy, Or.inl hn⟩
      · exact Finset.mem_filter.mpr ⟨hy, Or.inr hn⟩
  exact ⟨hCard, hDet, hSum x (Or.inl rfl), hSum x' (Or.inr rfl)⟩

private theorem background_zeta_holder (hRM : (S.L : ℝ)^2 ≤ S.toDomSeq.RM)
    (y : Bp S) {β : ℝ} (hβ : β ≤ 1) :
    holderNorm S.L (S.toDomSeq.sc y.val) (oneC : Cfg) β
        (fun (_ : Unit) x => (S.toDomSeq.zeta y.val x : ℂ) • (1 : Mat)) ≤ 2^15 * (S.L : ℝ)^2 ∧
      ‖S.toDomSeq.zeta y.val‖ ≤ 1 := by
  classical
  let T := S.toDomSeq
  let ζ := T.zeta y.val
  let j := T.sc y.val
  let C : ℝ := 2^15 * (S.L : ℝ)^2
  obtain ⟨hRange, _, _, _, hLip⟩ := T.block_partition hRM
  have hy : y.val ∈ T.B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.mem_detB_iff_inLat y.val).1 y.property⟩
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨(holderNorm_le_iff hC).2 ?_, ?_⟩
  · intro _ x x' γ hne hDist hγ
    apply (term_le_iff hne S.Lpos _ _).2
    rw [Ad_smul_one, ← sub_smul, ← Complex.ofReal_sub, norm_smul, norm_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have h := hLip y.val hy x x' hDist
    change |ζ x - ζ x'| ≤ C * (Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j at h
    have hPos : 0 < (S.L : ℝ)^j := pow_pos (by exact_mod_cast S.Lpos) _
    have hRat : (Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j ≤ 1 :=
      (div_le_one hPos).2 (by exact_mod_cast hDist)
    refine h.trans ?_
    rw [mul_div_assoc, mul_comm C]
    have hExponent := Real.rpow_le_rpow_of_exponent_ge
      (div_pos (by exact_mod_cast d1_pos hne) hPos) hRat hβ
    rw [Real.rpow_one] at hExponent
    exact mul_le_mul_of_nonneg_right hExponent hC
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hRange y.val hy x).1]
    exact (hRange y.val hy x).2

private theorem background_rpow_scale {L a a' β : ℝ}
    (hL : 1 ≤ L) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hle : a ≤ L * a')
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    a ^ (2 + β) ≤ L ^ 3 * a' ^ (2 + β) := by
  have hP : 0 ≤ 2 + β := by linarith
  have hL' : 0 ≤ L := zero_le_one.trans hL
  calc
    _ ≤ (L * a') ^ (2 + β) := Real.rpow_le_rpow ha hle hP
    _ = L ^ (2 + β) * a' ^ (2 + β) := Real.mul_rpow hL' ha'
    _ ≤ L ^ 3 * a' ^ (2 + β) := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by norm_num; linarith))
        (Real.rpow_nonneg ha' _)

private theorem background_holder_sum_le {ι σ : Type*} [Finite ι]
    (U : Cfg) (j : ℕ) (β : ℝ) (s : Finset σ) (f : σ → ι → Fine → Mat) :
    holderNorm S.L j U β (∑ c ∈ s, f c) ≤ ∑ c ∈ s, holderNorm S.L j U β (f c) := by
  have hNonneg : 0 ≤ ∑ c ∈ s, holderNorm S.L j U β (f c) :=
    Finset.sum_nonneg fun _ _ => holderNorm_nonneg
  apply (holderNorm_le_iff hNonneg).2
  intro i x x' γ hne hdist hγ
  let p := ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j)^(-β)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  simp only [Finset.sum_apply, Ad_sum, ← Finset.sum_sub_distrib]
  change p * ‖∑ c ∈ s, (Ad (U.hol γ) (f c i x') - f c i x)‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => le_holderNorm (f := f c) i hne hdist hγ

/-- A cutoff at one determining site can be applied before summing
the directional response. -/
theorem retained_background_direction_cutoff {G : GaugeGroup N}
    (U : Cfg) {δ βb B₆ B₆' : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B₆')
    (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hSum : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (D : (LBond S → Mat) →L[ℂ] Forms)
    (hSingle : ∀ c : LBond S, ∀ A ∈ G.lieC,
      RetainedBackgroundDerivativeBounds U c δ βb B₆ B₆' ‖singleDirection c A‖ (D (singleDirection c A)))
    (s : Finset (LBond S)) (b : LBond S → Mat) (hb : ∀ c, b c ∈ G.lieC) (hs : ∀ c ∉ s, b c = 0)
    (y : Bp S) (ζ : Fine → ℝ) (hζ : ∀ x, S.L ^ S.toDomSeq.sc y.val ≤ Blocks.dinf y.val x → ζ x = 0)
    {β : ℝ} (hβ : 0 ≤ β) (hβb : β ≤ βb) :
    let j := S.toDomSeq.sc y.val
    let a := sp S.L S.k j
    let Cζ := holderNorm S.L j (oneC : Cfg) β (fun (_ : Unit) x => (ζ x : ℂ) • (1 : Mat)) + ‖ζ‖
    a^(2 + β) * holderNorm S.L S.k U β
      (fun i x => (ζ x : ℂ) • retainedBackgroundGradient U (D b) i x) ≤
      (8 * B₆' * Cζ * (S.toContSeq).c1 (1 / 2) δ) *
        Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val) * ‖b‖ := by
  intro j a Cζ
  let K (c : LBond S) := D (singleDirection c (b c))
  let f (c : LBond S) (i : Fin 4 × Fin 4) (x : Fine) :=
    (ζ x : ℂ) • retainedBackgroundGradient U (K c) i x
  have ha : 0 ≤ a := (Lattices.sp_pos S.Lpos _).le
  have hCζ : 0 ≤ Cζ := add_nonneg holderNorm_nonneg (norm_nonneg _)
  have hK : D b = ∑ c ∈ s, K c := by
    simpa only [K, map_sum] using congrArg D (retained_background_direction_single_sum s b hs)
  have hF : (fun i x => (ζ x : ℂ) • retainedBackgroundGradient U (D b) i x) = ∑ c ∈ s, f c := by
    rw [hK]
    funext i x
    simp only [f, Finset.sum_apply, retainedBackgroundGradient, ← Finset.smul_sum]
    simpa only [Finset.sum_apply] using congrArg (fun g : Fine → Mat => (ζ x : ℂ) • g x)
      (SFBounds.Dfw_sum S (aC S) U i.1 s (fun c => K c i.2))
  have hOne (c : LBond S) :
      a^(2 + β) * holderNorm S.L S.k U β (f c) ≤
        B₆' * Cζ * Real.exp (-δ * S.dF y.val (initialFine S c)) * ‖b‖ := by
    have h := ((hSingle c (b c) (hb c)) y).2 ζ hζ β hβ hβb
    exact h.trans (mul_le_mul_of_nonneg_left (background_direction_norm_single c b)
      (mul_nonneg (mul_nonneg hB hCζ) (Real.exp_pos _).le))
  calc
    _ ≤ a^(2 + β) * ∑ c ∈ s, holderNorm S.L S.k U β (f c) := by
      rw [hF]
      exact mul_le_mul_of_nonneg_left (background_holder_sum_le U S.k β s f) (Real.rpow_nonneg ha _)
    _ = ∑ c ∈ s, (a^(2 + β) * holderNorm S.L S.k U β (f c)) := Finset.mul_sum _ _ _
    _ ≤ ∑ c ∈ s, (B₆' * Cζ * Real.exp (-δ * S.dF y.val (initialFine S c)) * ‖b‖) :=
      Finset.sum_le_sum fun c _ => hOne c
    _ = B₆' * Cζ * (∑ c ∈ s, Real.exp (-δ * S.dF y.val (initialFine S c))) * ‖b‖ := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ B₆' * Cζ * (8 * (S.toContSeq).c1 (1 / 2) δ *
        Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val)) * ‖b‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (retained_background_bond_summation S hδ hRM hSum s y) (mul_nonneg hB hCζ))
        (norm_nonneg b)
    _ = _ := by ring

private theorem background_holder_rescale (S : SeqDom) (j : ℕ) {β : ℝ}
    {x x' : Site (SequenceAverages.N0 S)} (hne : x ≠ x') :
    sp S.L S.k j ^ 2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j)^(-β) *
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^S.k)^β = sp S.L S.k j ^ (2 + β) := by
  let a := sp S.L S.k j
  let p := (Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j
  let q := (Blocks.d1 x x' : ℝ) / (S.L : ℝ)^S.k
  have hD : 0 < (Blocks.d1 x x' : ℝ) := by exact_mod_cast d1_pos hne
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hp : 0 < p := div_pos hD (pow_pos hL _)
  have hq : 0 < q := div_pos hD (pow_pos hL _)
  have ha : 0 < a := Lattices.sp_pos S.Lpos _
  have hRatio : q / p = a := by
    dsimp only [p, q, a, sp, eta]
    field_simp
  calc
    _ = a^2 * (q / p)^β := by
      change a^2 * p^(-β) * q^β = _
      rw [Real.div_rpow hq.le hp.le, Real.rpow_neg hp.le, div_eq_mul_inv]
      ring
    _ = _ := by rw [hRatio, ← Real.rpow_natCast, ← Real.rpow_add ha]; simp [a]

/-- The covariant Hölder bound of point 40 for the physical
directional derivative. -/
theorem retained_background_direction_holder {G : GaugeGroup N}
    (U : Cfg) {δ βb B₆ B₆' : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B₆')
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (hPartition : (S.L : ℝ)^2 ≤ S.toDomSeq.RM)
    (hSum : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (D : (LBond S → Mat) →L[ℂ] Forms)
    (hSingle : ∀ c : LBond S, ∀ A ∈ G.lieC,
      RetainedBackgroundDerivativeBounds U c δ βb B₆ B₆' ‖singleDirection c A‖ (D (singleDirection c A)))
    (s : Finset (LBond S)) (b : LBond S → Mat) (hb : ∀ c, b c ∈ G.lieC) (hs : ∀ c ∉ s, b c = 0)
    {β : ℝ} (hβ : 0 ≤ β) (hβb : β ≤ βb) (hβ₁ : β ≤ 1)
    (x x' : Fine) (hx : x ≠ x') (hxx : S.toDomSeq.sc x = S.toDomSeq.sc x')
    (hDist : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc x)
    (γ : List (Bond (SequenceAverages.N0 S))) (hγ : IsShortest x x' γ)
    (i : Fin 4 × Fin 4) :
    let j := S.toDomSeq.sc x
    let a := sp S.L S.k j
    let Cζ := 2^15 * (S.L : ℝ)^2
    let C_K := 768 * (S.L : ℝ)^3 * B₆' * (Cζ + 1) * (S.toContSeq).c1 (1 / 2) δ
    a^2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j)^(-β) *
      ‖Ad (U.hol γ) (retainedBackgroundGradient U (D b) i x') -
        retainedBackgroundGradient U (D b) i x‖ ≤
      C_K * Real.exp (-(δ / 2) * retainedDirectionPairDistance S s x x') * ‖b‖ := by
  classical
  intro j a Cζ C_K
  let A := retainedDirectionCover S x x'
  let g := retainedBackgroundGradient U (D b)
  let f (y : Fine) (i : Fin 4 × Fin 4) (x : Fine) := (S.toDomSeq.zeta y x : ℂ) • g i x
  let e := Real.exp (-(δ / 2) * retainedDirectionPairDistance S s x x')
  let c₁ := (S.toContSeq).c1 (1 / 2) δ
  let H := 8 * (S.L : ℝ)^3 * B₆' * (Cζ + 1) * c₁ * e * ‖b‖
  have hCζ : 0 ≤ Cζ := by dsimp [Cζ]; positivity
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁, Summation.ContSeq.c1]; positivity
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast Nat.one_le_of_lt S.Lpos
  obtain ⟨hCard, hDet, hAt, hAt'⟩ := background_cover_bounds hPartition x x'
  have hPart (u : Fine) (hu : ∑ y ∈ A, S.toDomSeq.zeta y u = 1) : ∑ y ∈ A, f y i u = g i u := by
    simp only [f, ← Finset.sum_smul, ← Complex.ofReal_sum, hu, Complex.ofReal_one, one_smul]
  have hDistK : Blocks.d1 x x' ≤ S.L ^ S.k :=
    hDist.trans (Nat.pow_le_pow_right S.Lpos (S.toDomSeq.sc_le x))
  let p := ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j)^(-β)
  let q := ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^S.k)^β
  have ha : 0 ≤ a := (Lattices.sp_pos S.Lpos _).le
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hDiff : ‖Ad (U.hol γ) (g i x') - g i x‖ ≤ q * ∑ y ∈ A, holderNorm S.L S.k U β (f y) := by
    rw [← hPart x hAt, ← hPart x' hAt', Ad_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ =>
      norm_sub_le_holderNorm (f := f y) S.Lpos i hx hDistK hγ)
  have hScale (y : Fine) (hy : y ∈ A) :
      a ≤ (S.L : ℝ) * sp S.L S.k (S.toDomSeq.sc y) := by
    have hRM : (S.L : ℝ) ≤ S.toDomSeq.RM :=
      (le_self_pow₀ hL₁ (by norm_num : (2 : ℕ) ≠ 0)).trans hPartition
    have h : Blocks.dinf x y < S.L ^ S.toDomSeq.sc y ∨ Blocks.dinf x' y < S.L ^ S.toDomSeq.sc y :=
      (Finset.mem_filter.mp hy).2
    have hj : j ≤ S.toDomSeq.sc y + 1 := by
      rcases h with h | h
      · exact (S.toDomSeq.near_scale hRM h).2
      · change S.toDomSeq.sc x ≤ _
        rw [hxx]
        exact (S.toDomSeq.near_scale hRM h).2
    exact (S.sp_mono hj).trans_eq (SeqDom.sp_succ _ _ _)
  have hTerm (y : Fine) (hy : y ∈ A) :
      a^(2 + β) * holderNorm S.L S.k U β (f y) ≤ H := by
    let y' : Bp S := ⟨y, hDet y hy⟩
    let a' := sp S.L S.k (S.toDomSeq.sc y)
    let ζ := S.toDomSeq.zeta y
    let C' := holderNorm S.L (S.toDomSeq.sc y) (oneC : Cfg) β
      (fun (_ : Unit) x => (ζ x : ℂ) • (1 : Mat)) + ‖ζ‖
    let ey := Real.exp (-(δ / 2) * retainedDirectionDistance S s y)
    obtain ⟨hH, hSup⟩ := background_zeta_holder (N := N) hPartition y' hβ₁
    have hC' : C' ≤ Cζ + 1 := add_le_add hH hSup
    have hζ (u : Fine) (hu : S.L ^ S.toDomSeq.sc y ≤ Blocks.dinf y u) : ζ u = 0 := by
      exact S.toDomSeq.zeta_eq_zero (Blocks.dinf_comm y u ▸ hu)
    have hW := retained_background_direction_cutoff U hδ hB hRM hSum D hSingle s b hb hs y' ζ hζ hβ hβb
    have hMin : retainedDirectionPairDistance S s x x' ≤ retainedDirectionDistance S s y :=
      csInf_le (A.finite_toSet.image _).bddBelow ⟨y, hy, rfl⟩
    have he : ey ≤ e := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hMin (by linarith only [hδ]))
    have hCoef : 8 * B₆' * C' * c₁ * ey * ‖b‖ ≤
        8 * B₆' * (Cζ + 1) * c₁ * e * ‖b‖ := by
      have hMul : 8 * B₆' * C' ≤ 8 * B₆' * (Cζ + 1) :=
        mul_le_mul_of_nonneg_left hC' (mul_nonneg (by norm_num) hB)
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hMul hc₁) he
        (Real.exp_pos _).le (by positivity)) (norm_nonneg _)
    calc
      _ ≤ (S.L : ℝ)^3 * a'^(2 + β) * holderNorm S.L S.k U β (f y) :=
        mul_le_mul_of_nonneg_right
          (background_rpow_scale hL₁ ha (Lattices.sp_pos S.Lpos _).le (hScale y hy) hβ hβ₁)
          holderNorm_nonneg
      _ ≤ (S.L : ℝ)^3 * (8 * B₆' * (Cζ + 1) * c₁ * e * ‖b‖) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hW.trans hCoef) (by positivity)
      _ = H := by dsimp only [H]; ring
  have hH₀ : 0 ≤ H := by dsimp only [H, e]; positivity
  calc
    _ ≤ a^2 * p * (q * ∑ y ∈ A, holderNorm S.L S.k U β (f y)) :=
      mul_le_mul_of_nonneg_left hDiff (mul_nonneg (sq_nonneg _) hp)
    _ = ∑ y ∈ A, a^(2 + β) * holderNorm S.L S.k U β (f y) := by
      rw [← mul_assoc, background_holder_rescale S j hx, Finset.mul_sum]
    _ ≤ ∑ _y ∈ A, H := Finset.sum_le_sum hTerm
    _ ≤ 96 * H := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hH₀
    _ = _ := by dsimp only [H, C_K]; ring

/-- A determining site in the two-point cover can differ by at most
one scale from the pair and is within one coarse spacing of a site. -/
theorem retained_background_direction_cover_geometry (hRM : (S.L : ℝ) ≤ S.toDomSeq.RM)
    (x x' : Fine) (hxx : S.toDomSeq.sc x = S.toDomSeq.sc x') (y : Fine)
    (hy : y ∈ retainedDirectionCover S x x') :
    let j := S.toDomSeq.sc x
    let j' := S.toDomSeq.sc y
    j - 1 ≤ j' ∧ j' ≤ j + 1 ∧
    (dist (S.ef x) (S.ef y) ≤ S.L * sp S.L S.k j ∨ dist (S.ef x') (S.ef y) ≤ S.L * sp S.L S.k j) := by
  classical
  intro j j'
  have hNear : Blocks.dinf x y < S.L ^ j' ∨ Blocks.dinf x' y < S.L ^ j' :=
    (Finset.mem_filter.mp hy).2
  have hGeometry (u : Fine) (hu : S.toDomSeq.sc u = j)
      (h : Blocks.dinf u y < S.L ^ j') :
      j - 1 ≤ j' ∧ j' ≤ j + 1 ∧ dist (S.ef u) (S.ef y) ≤ S.L * sp S.L S.k j := by
    obtain ⟨hScale, hScale'⟩ := S.toDomSeq.near_scale hRM h
    rw [hu] at hScale hScale'
    refine ⟨by omega, hScale, ?_⟩
    rw [dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S)]
    have hDist := mul_le_mul_of_nonneg_right
      (show (Blocks.dinf u y : ℝ) ≤ (S.L : ℝ)^j' by exact_mod_cast h.le) (a0_pos S).le
    exact hDist.trans ((S.sp_mono hScale).trans_eq (SeqDom.sp_succ _ _ _))
  rcases hNear with h | h
  · obtain ⟨h₀, h₁, h₂⟩ := hGeometry x rfl h
    exact ⟨h₀, h₁, Or.inl h₂⟩
  · obtain ⟨h₀, h₁, h₂⟩ := hGeometry x' hxx.symm h
    exact ⟨h₀, h₁, Or.inr h₂⟩

/-- The derivative of the physical background solution in a
direction supported on any finite set of layer bonds. -/
theorem retained_background_direction {G : GaugeGroup N} {hG : G.LieInput} {U : Cfg}
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (V₀ : LBond S → Matˣ) (B : LBond S → Mat)
    {δ βb B₆ B₆' : ℝ} (hδ : 0 < δ) (hB₆ : 0 ≤ B₆) (hB₆' : 0 ≤ B₆') (hβb : βb ≤ 1)
    (hPartition : (S.L : ℝ)^2 ≤ S.toDomSeq.RM)
    (hSum : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSingle : ∀ c : LBond S, ∀ A ∈ G.lieC,
      RetainedBackgroundDerivativeBounds U c δ βb B₆ B₆' ‖singleDirection c A‖
        (fderiv ℂ (retainedBackgroundSolution d V₀) B (singleDirection c A)))
    (s : Finset (LBond S)) (b : LBond S → Mat) (hb : ∀ c, b c ∈ G.lieC) (hs : ∀ c ∉ s, b c = 0) :
    let K := fderiv ℂ (retainedBackgroundSolution d V₀) B b
    let Cζ := 2^15 * (S.L : ℝ)^2
    let C_K := 768 * (S.L : ℝ)^3 * B₆' * (Cζ + 1) * (S.toContSeq).c1 (1 / 2) δ
    (∀ y : Bp S, ∑ c ∈ s, Real.exp (-δ * S.dF y.val (initialFine S c)) ≤
      8 * (S.toContSeq).c1 (1 / 2) δ * Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val)) ∧
    (∀ y : Bp S, ∀ x : Fine, bc S.toDomSeq x = y.val →
      let a := sp S.L S.k (S.toDomSeq.sc y.val)
      a * ‖fun i => K i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U K i x‖ ≤
        8 * B₆ * (S.toContSeq).c1 (1 / 2) δ *
          Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val) * ‖b‖) ∧
    ∀ x x' : Fine, x ≠ x' → S.toDomSeq.sc x = S.toDomSeq.sc x' →
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc x → ∀ γ, IsShortest x x' γ →
      ∀ β, 0 ≤ β → β ≤ βb → ∀ i,
      let j := S.toDomSeq.sc x
      let a := sp S.L S.k j
      a^2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j)^(-β) *
        ‖Ad (U.hol γ) (retainedBackgroundGradient U K i x') - retainedBackgroundGradient U K i x‖ ≤
          C_K * Real.exp (-(δ / 2) * retainedDirectionPairDistance S s x x') * ‖b‖ := by
  intro K Cζ C_K
  have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast Nat.one_le_of_lt S.Lpos
  have hRM' : (S.L : ℝ) ≤ S.toDomSeq.RM := (le_self_pow₀ hL (by norm_num : (2 : ℕ) ≠ 0)).trans hPartition
  have hRM : S.L ≤ S.R * S.L ^ S.mM := by
    rw [toDomSeq_RM] at hRM'
    exact_mod_cast hRM'
  exact ⟨retained_background_bond_summation S hδ hRM hSum s,
    retained_background_direction_values U hδ hB₆ hRM hSum _ hSingle s b hb hs,
    fun x x' hx hxx hDist γ hγ β hβ hβ' i =>
      retained_background_direction_holder U hδ hB₆' hRM hPartition hSum _ hSingle s b hb hs
        hβ hβ' (hβ'.trans hβb) x x' hx hxx hDist γ hγ i⟩

end

end CoreLean.RetainedVariational
