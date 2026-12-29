module

public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.LatticeStencil

/-!
# The linear parts of the averages of the levels as stencils

The derivative at `B = 0` of `B ↦ (1/i) log M^i(e^{iB})` is the straight average `L^i Q_i` up to
the gradient of a function `Λ_i` on `T^{(i)}`
(`Scales.exists_hasFDerivAt_logField_fieldAverage_expField`).  Here `Λ_i` is made explicit.  The
means of the path sums over a block, applied to a gradient `dλ`, are the mean of `λ` over the block
minus its value at the centre (`siteTerm_bondGradient`), so the recursion of the levels becomes
`Λ_{i+1}(y) = Λ_i(L y) + (Σ_{x} mean over the paths y → x)(L^i Q_i)`, with no product of the
constants of the steps: `Λ_i` is a stencil whose coefficients sum to at most `2 L^i` in absolute
value, with offsets at most `L^i`, on every torus the same (Core `prop:relative-average`(viii)).

## Main definitions

* `lineStencil h`, `siteStencil h`, `gradStencil`: the straight average, the means of the path sums
  over a block and the gradient.
* `gaugeStencil L i`, `averageStencil L i`: the stencils of `Λ_i` and of `L^i Q_i - dΛ_i`.
* `Scales.gaugeAverage`: the map `A ↦ Λ_i(A)`.

## Main statements

* `isBounded_averageStencil`: coefficients of sum at most `5 L^i`, offsets at most `2 L^i`.
* `Scales.step_comp_op_averageStencil`: the recursion of the levels.
* `Scales.hasFDerivAt_logField_fieldAverage_expField`: the derivative of the averages of the levels
  is the operator of `averageStencil`.

## References

* Core `prop:relative-average`(iii)–(v), (viii), `prop:relative-average-order`(i), (v),
  `eq:composite-linear-part`.
-/

@[expose] public section

open Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup LatticePaths BlockPaths RelativeAverage LatticeStencil

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### Paths -/

section Path

/-- The stencil of the sum of a form along an integer path. -/
def pathStencil (γ : List IBond) : (Fin 4 × (Fin 4 → ℤ)) →₀ ℝ :=
  (γ.map fun b ↦ Finsupp.single (b.2.1, ipos b) (if b.2.2 then 1 else -1)).sum

theorem pathStencil_cons (b : IBond) (γ : List IBond) : pathStencil (b :: γ) =
    Finsupp.single (b.2.1, ipos b) (if b.2.2 then 1 else -1) + pathStencil γ := by
  rw [pathStencil, List.map_cons, List.sum_cons, pathStencil]

theorem isBounded_pathStencil {D' : Type*} {R : ℕ} : ∀ {γ : List IBond},
    (∀ b ∈ γ, ∀ μ, |ipos b μ| ≤ R) →
      IsBounded (fun _ : D' ↦ pathStencil γ) (γ.length : ℝ) R
  | [], _ => by
    simpa [pathStencil] using! (IsBounded.zero (D := Fin 4) (D' := D')).mono le_rfl R.zero_le
  | b :: γ, h => by
    have h1 := IsBounded.single (D' := D') (e := fun _ ↦ (b.2.1, ipos b)) (R := R)
      (fun _ μ ↦ h b List.mem_cons_self μ) (if b.2.2 then 1 else -1)
    have h2 := isBounded_pathStencil (D' := D') fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')
    refine ((h1.add h2).mono (le_of_eq ?_) le_rfl).congr fun _ ↦ (pathStencil_cons b γ).symm
    rw [List.length_cons]
    split_ifs <;> simp [add_comm]

variable {n : ℕ} [NeZero n]

/-- **The sum of a form along the image of an integer path** is the value of its stencil. -/
theorem proj_BsumL_map_ib (A : Fin 4 × Site n → LieSpace hG) (y : Site n) : ∀ γ : List IBond,
    LieSpace.proj hG (BsumL (γ.map (ib y)) (valForm hG A)) =
      Finsupp.linearCombination ℝ (fun e ↦ A (e.1, ofs y e.2)) (pathStencil γ)
  | [] => by simp [BsumL, pathStencil]
  | b :: γ => by
    rw [List.map_cons, BsumL_cons, add_apply, map_add, proj_BsumL_map_ib A y γ, pathStencil_cons,
      map_add, Finsupp.linearCombination_single]
    congr 1
    obtain ⟨v, ν, s⟩ := b
    cases s
    · have h : ofs y v - unit n ν = ofs y (v - Pi.single ν 1) := by
        rw [sub_eq_add_neg v, ← Pi.single_neg, ofs_add_single, neg_one_zsmul, sub_eq_add_neg]
      simp [bondL, ib, ipos, h]
    · simp [bondL, ib, ipos]

/-- **The sum of a gradient along a path telescopes.** -/
theorem BsumL_bondGradient (l : Site n → LieSpace hG) : ∀ (γ : List (Bond n)) (z : Site n),
    Chain z γ → LieSpace.proj hG (BsumL γ (valForm hG (bondGradient (LieSpace hG) l))) =
      l (endpt z γ) - l z
  | [], z, _ => by simp [BsumL, endpt]
  | b :: γ, z, ⟨hz, h⟩ => by
    rw [BsumL_cons, add_apply, map_add, BsumL_bondGradient l γ _ h, endpt, ← hz]
    obtain ⟨v, ν, s⟩ := b
    have hu : (Pi.single ν 1 : Site n) = unit n ν := rfl
    cases s
    · simp [bondL, Bond.plus, bondGradient_apply, hu]
    · simp [bondL, Bond.plus, bondGradient_apply, hu]

end Path

/-! ### One step -/

/-- **The stencil of the straight average** `Q(id)` over the cubes of side `2h + 1`. -/
def lineStencil (h : ℕ) : LatticeStencil (Fin 4) (Fin 4) :=
  ((((2 * h + 1 : ℕ) : ℝ) ^ 5)⁻¹ : ℝ) • ∑ x : Pts h, ∑ t ∈ range (2 * h + 1),
    (fun μ ↦ Finsupp.single (μ, offP h x + Pi.single μ (t : ℤ)) 1 : LatticeStencil _ _)

/-- **The stencil of the means of the path sums over a block** (`RelativeAverage.siteL`). -/
def siteStencil (h : ℕ) : LatticeStencil (Fin 4) Unit :=
  ((((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ : ℝ) • ∑ x : Pts h, ((nG h x : ℝ)⁻¹ • ∑ i,
    (fun _ ↦ pathStencil (istair (offP h x) (ordG h x (enumG h x i)) 0) : LatticeStencil _ _))

/-- **The stencil of the gradient** of the functions on the sites. -/
def gradStencil : LatticeStencil Unit (Fin 4) :=
  (fun μ ↦ Finsupp.single ((), Pi.single μ 1) 1) - fun _ ↦ Finsupp.single ((), 0) 1

theorem isBounded_lineStencil (h : ℕ) : (lineStencil h).IsBounded 1 (3 * h) := by
  have hb : ∀ x : Pts h, ∀ t ∈ range (2 * h + 1), IsBounded
      (fun μ : Fin 4 ↦ Finsupp.single (μ, offP h x + Pi.single μ (t : ℤ)) (1 : ℝ)) 1 (3 * h) :=
    fun x t ht ↦ by
      have ht := mem_range.1 ht
      simpa using IsBounded.single (D' := Fin 4)
        (e := fun μ ↦ (μ, offP h x + Pi.single μ (t : ℤ))) (R := 3 * h) (fun μ ν ↦ by
          have := offP_inM h x ν
          rcases eq_or_ne ν μ with rfl | hν
          · simp only [Pi.add_apply, Pi.single_eq_same, abs_le]
            omega
          · simp only [Pi.add_apply, Pi.single_eq_of_ne hν, abs_le]
            omega) 1
  refine ((IsBounded.sum fun x _ ↦ IsBounded.sum (hb x)).smul _).mono (le_of_eq ?_) le_rfl
  have h0 : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := by positivity
  rw [abs_of_pos (by positivity)]
  simp only [sum_const, card_univ, card_range, card_pts, nsmul_eq_mul, mul_one]
  push_cast at h0 ⊢
  field_simp

theorem isBounded_siteStencil (h : ℕ) : (siteStencil h).IsBounded (4 * h) h := by
  have hb (x : Pts h) (i : Fin (nG h x)) : IsBounded (fun _ : Unit ↦
      pathStencil (istair (offP h x) (ordG h x (enumG h x i)) 0)) (4 * h) h := by
    refine (isBounded_pathStencil fun b hb σ ↦ ?_).mono ?_ le_rfl
    · have := ipos_block x (enumG h x i) 0 b hb σ
      simp only [Pi.zero_apply] at this
      rw [abs_le]
      omega
    · have h1 := BlockHolonomies.length_stair_le (n := 1) 0 (offP_inM h x)
        (ordG_perm h x (enumG h x i))
      rw [stair_map, List.length_map] at h1
      exact_mod_cast h1
  have hx (x : Pts h) : IsBounded ((nG h x : ℝ)⁻¹ • ∑ i, (fun _ ↦ pathStencil
      (istair (offP h x) (ordG h x (enumG h x i)) 0) : LatticeStencil (Fin 4) Unit)) (4 * h) h := by
    have hn : (0 : ℝ) < nG h x := by exact_mod_cast card_ords_pos (offP h x)
    refine ((IsBounded.sum fun i _ ↦ hb x i).smul _).mono (le_of_eq ?_) le_rfl
    rw [abs_of_pos (by positivity), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ((IsBounded.sum fun x _ ↦ hx x).smul _).mono (le_of_eq ?_) le_rfl
  rw [abs_of_pos (by positivity), sum_const, card_univ, card_pts, nsmul_eq_mul]
  push_cast
  field_simp

theorem isBounded_gradStencil : gradStencil.IsBounded 2 1 := by
  refine ((IsBounded.single (R := 1) (fun μ ν ↦ ?_) 1).sub
    (IsBounded.single (R := 1) (fun μ ν ↦ ?_) 1)).mono (le_of_eq (by norm_num)) le_rfl
  · rcases eq_or_ne ν μ with rfl | hν
    · simp
    · simp [Pi.single_eq_of_ne hν]
  · simp

variable {m n : ℕ}

theorem op_lineStencil {E : Type*} [AddCommGroup E] [Module ℝ E] (h : ℕ) (ι : Site m → Site n) :
    (lineStencil h).op E ι = blockLineAverage E h ι := by
  refine LinearMap.ext fun A ↦ funext fun b ↦ ?_
  rw [op_apply, lineStencil, blockLineAverage_apply, Pi.smul_apply, map_smul]
  simp only [Finset.sum_apply, map_sum, Finsupp.linearCombination_single, one_smul]
  congr 1
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun t _ ↦ congrArg (fun z ↦ A (b.1, z)) ?_
  funext σ
  rcases eq_or_ne σ b.1 with rfl | hσ
  · simp [ofs, unit, add_assoc]
  · simp [ofs, unit, Pi.single_eq_of_ne hσ]

theorem op_gradStencil_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (l : Unit × Site n → E)
    (b : Fin 4 × Site n) :
    gradStencil.op E id l b = bondGradient E (fun y ↦ l ((), y)) b := by
  have h (μ : Fin 4) : (fun i ↦ ((Pi.single μ 1 : Fin 4 → ℤ) i : ZMod n)) = Pi.single μ 1 := by
    funext i
    rcases eq_or_ne i μ with rfl | hi
    · simp
    · simp [Pi.single_eq_of_ne hi]
  rw [op_apply, gradStencil, Pi.sub_apply, map_sub]
  simp only [Finsupp.linearCombination_single, one_smul, bondGradient_apply, ofs, h, id]
  exact congrArg (fun z ↦ _ - l ((), z)) (by simp [← Pi.zero_def])

/-- The operator of a stencil on a transported form. -/
theorem op_formCast {D' E : Type*} [AddCommGroup E] [Module ℝ E]
    (σ : LatticeStencil (Fin 4) D') {n' : ℕ} (h : n = n') (ι : Site m → Site n')
    (A : Fin 4 × Site n → E) : σ.op E ι (formCast E h A) = σ.op E (Site.cast h.symm ∘ ι) A := by
  subst h
  rfl

/-- The block mean of a transported function. -/
theorem blockMean_comp_cast {E : Type*} [AddCommGroup E] [Module ℝ E] {n' : ℕ} (h : n = n')
    (r : ℕ) (ι : Site m → Site n') (l : Site n → E) :
    blockMean E r ι (fun x ↦ l (x.cast h.symm)) = blockMean E r (Site.cast h.symm ∘ ι) l := by
  subst h
  rfl

section Site

variable {m L : ℕ} [NeZero (L * m)]

/-- The means of the path sums over a block, read in `𝔤`. -/
theorem proj_siteL_apply {n : ℕ} [NeZero n] (z : Site n) (h : ℕ) (B : Form1 N n) :
    LieSpace.proj hG (siteL z h B) = ((((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ : ℝ) • ∑ x : Pts h,
      (nG h x : ℝ)⁻¹ • ∑ i, LieSpace.proj hG
        (BsumL (stair z (offP h x) (ordG h x (enumG h x i)) 0) B) := by
  have h1 : (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ = (((((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  have h2 (x : Pts h) : ((nG h x : ℂ))⁻¹ = (((nG h x : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  simp only [siteL, h1, h2, Complex.coe_smul, smul_apply, sum_apply, map_smul, map_sum, bsG]

/-- **The linear part of the logarithms of the site factors is the operator of `siteStencil`.** -/
theorem siteTerm_eq_op (A : Fin 4 × Site (L * m) → LieSpace hG) (y : Site m) :
    siteTerm hG L A y = (siteStencil (L / 2)).op (LieSpace hG) (scaleSite L) A ((), y) := by
  rw [siteTerm_apply, proj_siteL_apply, op_apply, siteStencil, Pi.smul_apply, map_smul]
  simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
  refine congrArg (_ • ·) (sum_congr rfl fun x _ ↦ congrArg (_ • ·) ?_)
  refine sum_congr rfl fun i _ ↦ ?_
  have h := stair_map (scaleSite L y) (offP (L / 2) x) (ordG (L / 2) x (enumG (L / 2) x i)) 0
  exact (congrArg (fun γ ↦ LieSpace.proj hG (BsumL γ (valForm hG A))) h).trans
    (proj_BsumL_map_ib hG A _ _)

/-- **The means of the path sums over a block of a gradient `dλ`** are the mean of `λ` over the
block minus its value at the centre. -/
theorem siteTerm_bondGradient (l : Site (L * m) → LieSpace hG) (y : Site m) :
    siteTerm hG L (bondGradient (LieSpace hG) l) y =
      blockMean (LieSpace hG) (L / 2) (scaleSite L) l y - l (scaleSite L y) := by
  have hp (x : Pts (L / 2)) (i : Fin (nG (L / 2) x)) : LieSpace.proj hG
      (BsumL (stair (scaleSite L y) (offP (L / 2) x) (ordG (L / 2) x (enumG (L / 2) x i)) 0)
        (valForm hG (bondGradient (LieSpace hG) l))) =
      l (ofs (scaleSite L y) (offP (L / 2) x)) - l (scaleSite L y) := by
    have hc := chain_endpt_stair (scaleSite L y) (offP (L / 2) x)
      (ordG (L / 2) x (enumG (L / 2) x i)) 0
    rw [ofs_zero, zero_add, offs_perm _ (ordG_perm _ x _)] at hc
    rw [BsumL_bondGradient hG l _ _ hc.1, hc.2]
  have hn (x : Pts (L / 2)) : (nG (L / 2) x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_ords_pos (offP (L / 2) x)).ne'
  rw [siteTerm_apply, proj_siteL_apply, blockMean_apply]
  simp only [hp, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (hn _), one_smul, sum_sub_distrib, smul_sub, card_pts]
  rw [Nat.cast_pow, inv_mul_cancel₀ (by positivity), one_smul]

end Site

/-! ### The levels -/

/-- **The stencil of `Λ_i`** (Core `prop:relative-average-order`(i), the linear part of the
logarithms of the gauge transformations `v_i` at `𝐔 = id`): the sum over the levels `l < i` of the
means of the path sums over the blocks of `T^{(l)}` of `L^l Q_l`. -/
def gaugeStencil (L i : ℕ) : LatticeStencil (Fin 4) Unit :=
  ∑ l ∈ range i, (siteStencil (L / 2)).comp ((L ^ l : ℝ) • lineStencil (Blocks.half L l))
    (L ^ l : ℕ)

/-- **The stencil of the linear part of the average of the level `i`**, `L^i Q_i - d Λ_i`. -/
def averageStencil (L i : ℕ) : LatticeStencil (Fin 4) (Fin 4) :=
  (L ^ i : ℝ) • lineStencil (Blocks.half L i) - gradStencil.comp (gaugeStencil L i) (L ^ i : ℕ)

section Bounds

variable {L : ℕ} (hL : Odd L) (h3 : 3 ≤ L)

include hL h3 in
/-- **The bounds of `Λ_i`**: the constants of the steps add up, to a geometric sum. -/
theorem isBounded_gaugeStencil (i : ℕ) : (gaugeStencil L i).IsBounded (2 * L ^ i) (L ^ i) := by
  obtain ⟨h, rfl⟩ := hL
  have hh : (2 * h + 1) / 2 = h := by omega
  have key : ∀ l ∈ range i, ((siteStencil ((2 * h + 1) / 2)).comp
      (((2 * h + 1 : ℕ) ^ l : ℝ) • lineStencil (Blocks.half (2 * h + 1) l))
        ((2 * h + 1) ^ l : ℕ)).IsBounded (4 * h * (2 * h + 1 : ℕ) ^ l) ((2 * h + 1) ^ i) :=
    fun l hl ↦ by
      have h1 := Blocks.two_half_add_one (L := 2 * h + 1) ⟨h, rfl⟩ l
      refine ((isBounded_siteStencil _).comp ((isBounded_lineStencil _).smul _)
        (by positivity)).mono (le_of_eq ?_) ?_
      · rw [hh, abs_of_nonneg (by positivity), mul_one]
      · have h2 : (2 * h + 1) ^ (l + 1) ≤ (2 * h + 1) ^ i :=
          Nat.pow_le_pow_right (by omega) (mem_range.1 hl)
        rw [pow_succ] at h2
        rw [hh]
        have h4 : 1 ≤ h := by omega
        nlinarith [Nat.mul_le_mul_left ((2 * h + 1) ^ l) h4]
  refine (IsBounded.sum key).mono ?_ le_rfl
  rw [← mul_sum]
  have hg := geom_sum_mul ((2 * h + 1 : ℕ) : ℝ) i
  push_cast at hg ⊢
  nlinarith

include hL h3 in
/-- **The bounds of the linear part of the average of the level `i`.** -/
theorem isBounded_averageStencil (i : ℕ) :
    (averageStencil L i).IsBounded (5 * L ^ i) (2 * L ^ i) := by
  have h1 := Blocks.two_half_add_one hL i
  have hp : 1 ≤ L ^ i := Nat.one_le_pow _ _ (by omega)
  refine (((isBounded_lineStencil _).smul _).mono le_rfl (R' := 2 * L ^ i) (by omega)).sub
    ((isBounded_gradStencil.comp (isBounded_gaugeStencil hL h3 i) (by positivity)).mono le_rfl
      (R' := 2 * L ^ i) (by omega)) |>.mono (le_of_eq ?_) le_rfl
  rw [abs_of_nonneg (by positivity)]
  ring

end Bounds

namespace Scales

section Operators

variable (S : Scales) (E : Type*) [AddCommGroup E] [Module ℝ E] {i : ℕ}

/-- **The function `Λ_i`** on `T^{(i)}` of a form of the fine lattice, whose gradient is the
difference of the straight average and of the linear part of the average of the level `i` (Core
`prop:relative-average-order`(i)): the operator of `gaugeStencil`. -/
def gaugeAverage (i : ℕ) (hi : i ≤ S.mT + S.k) :
    (Fin 4 × Site S.size → E) →ₗ[ℝ] (Site (S.cellNum i) → E) :=
  LinearMap.funLeft ℝ E (fun y ↦ ((), y)) ∘ₗ (gaugeStencil S.L i).op E (S.levelEmbedding i hi)

theorem gaugeAverage_zero (hi : 0 ≤ S.mT + S.k) : S.gaugeAverage E 0 hi = 0 := by
  rw [gaugeAverage, gaugeStencil, range_zero, sum_empty, op_zero, LinearMap.comp_zero]

/-- `L^i` scales the offsets of the centres of the cells. -/
theorem isScaling_pow_levelEmbedding (hi : i ≤ S.mT + S.k) :
    IsScaling (S.L ^ i : ℕ) (S.levelEmbedding i hi) := by
  have h := S.isScaling_levelEmbedding hi
  rwa [Blocks.two_half_add_one S.odd_L] at h

/-- **The operator of `averageStencil`** is `L^i Q_i - d Λ_i`. -/
theorem op_averageStencil (hi : i ≤ S.mT + S.k) :
    (averageStencil S.L i).op E (S.levelEmbedding i hi) =
      (S.L ^ i : ℝ) • S.levelAverage E i hi - bondGradient E ∘ₗ S.gaugeAverage E i hi := by
  rw [averageStencil, op_sub, op_smul, op_lineStencil, levelAverage]
  congr 1
  refine LinearMap.ext fun A ↦ funext fun b ↦ ?_
  rw [← Function.comp_id (S.levelEmbedding i hi), ← op_op (S.isScaling_pow_levelEmbedding hi),
    op_gradStencil_apply]
  rfl

variable {E}

/-- **The recursion of `Λ_i`**: `Λ_{i+1}(y) = Λ_i(L y) + (Σ L^i Q_i A)(y)`, `Σ` the means of the
path sums over the blocks of `T^{(i)}`. -/
theorem gaugeAverage_succ_apply (hi : i + 1 ≤ S.mT + S.k) (A : Fin 4 × Site S.size → E)
    (y : Site (S.cellNum (i + 1))) :
    S.gaugeAverage E (i + 1) hi A y =
      S.gaugeAverage E i (by omega) A (S.stepEmbedding i hi y) +
        (siteStencil (S.L / 2)).op E (S.stepEmbedding i hi)
          ((S.L ^ i : ℝ) • S.levelAverage E i (by omega) A) ((), y) := by
  rw [gaugeAverage, gaugeStencil, sum_range_succ, op_add, levelEmbedding_succ,
    ← gaugeStencil, LinearMap.comp_apply, LinearMap.add_apply,
    ← op_op (S.isScaling_pow_levelEmbedding (by omega)), op_smul, op_lineStencil]
  rfl

/-- **The linear part of the average of one step after that of the level `i`** is that of the level
`i + 1` (Core `eq:composite-linear-part`, `prop:relative-average-order`(i) at `𝐔 = id`): the means
of the path sums over a block turn the gradient `d Λ_i` into the difference of the mean of `Λ_i`
over the block and its value at the centre, and the means over the blocks cancel. -/
theorem step_comp_op_averageStencil (hi : i < S.mT + S.k) :
    ((S.L : ℝ) • blockLineAverage (LieSpace hG) (S.L / 2) (scaleSite S.L) -
        bondGradient (LieSpace hG) ∘ₗ siteTerm hG S.L) ∘ₗ
      (formCast (LieSpace hG) (S.L_mul_cellNum_succ hi).symm).toLinearMap ∘ₗ
        (averageStencil S.L i).op (LieSpace hG) (S.levelEmbedding i hi.le) =
      (averageStencil S.L (i + 1)).op (LieSpace hG) (S.levelEmbedding (i + 1) hi) := by
  have h := S.comp_formCast_comp_smul_levelAverage_sub hi
    (siteTerm hG S.L) (S.gaugeAverage (LieSpace hG) i hi.le)
  rw [Nat.cast_pow, Nat.cast_pow] at h
  rw [S.op_averageStencil, S.op_averageStencil, h]
  congr 2
  refine LinearMap.ext fun B ↦ funext fun y ↦ ?_
  have hg : formCast (LieSpace hG) (S.L_mul_cellNum_succ hi).symm
      (bondGradient (LieSpace hG) (S.gaugeAverage (LieSpace hG) i hi.le B)) =
      bondGradient (LieSpace hG) fun x : Site _ ↦ S.gaugeAverage (LieSpace hG) i hi.le B
        (x.cast (S.L_mul_cellNum_succ hi)) := (bondGradient_comp_cast _ _).symm
  rw [S.gaugeAverage_succ_apply hi]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe,
    map_sub, Pi.add_apply, Pi.sub_apply, hg, siteTerm_bondGradient,
    LinearMap.smul_apply]
  have h1 : blockMean (LieSpace hG) (S.L / 2) (scaleSite S.L) (fun x : Site _ ↦
      S.gaugeAverage (LieSpace hG) i hi.le B (x.cast (S.L_mul_cellNum_succ hi))) y =
      blockMean (LieSpace hG) (S.L / 2) (S.stepEmbedding i hi)
        (S.gaugeAverage (LieSpace hG) i hi.le B) y :=
    congrFun (blockMean_comp_cast (S.L_mul_cellNum_succ hi).symm _ _ _) y
  have h2 : siteTerm hG S.L (formCast (LieSpace hG) (S.L_mul_cellNum_succ hi).symm
      ((S.L ^ i : ℝ) • S.levelAverage (LieSpace hG) i hi.le B)) y =
      (siteStencil (S.L / 2)).op (LieSpace hG) (S.stepEmbedding i hi)
        ((S.L ^ i : ℝ) • S.levelAverage (LieSpace hG) i hi.le B) ((), y) := by
    rw [siteTerm_eq_op, op_formCast]
    rfl
  rw [h1, h2, show Site.cast (S.L_mul_cellNum_succ hi) (scaleSite S.L y) =
    S.stepEmbedding i hi y from rfl]
  abel

end Operators

section Derivative

variable [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- **The linear part of the average of the level `i`** (Core `prop:relative-average`(iii),
`prop:relative-average-order`(i); Supplement `S-lem:level-lift`(iii)): the derivative at `B = 0` of
`B ↦ (1/i) log M^i(e^{iB})` is the operator of the stencil `averageStencil`, which is the same on
every torus and has coefficients of sum at most `5 L^i` (`isBounded_averageStencil`). -/
theorem hasFDerivAt_logField_fieldAverage_expField {i : ℕ} (hi : i ≤ S.k) :
    HasFDerivAt (fun B ↦ logField hG 1 (fieldAverage S hr i hi (expField hG 1 B)))
      ((averageStencil S.L i).op (LieSpace hG)
        (S.levelEmbedding i (by omega))).toContinuousLinearMap 0 := by
  induction i with
  | zero =>
    rw [op_averageStencil, gaugeAverage_zero, LinearMap.comp_zero, sub_zero, pow_zero, one_smul]
    refine (LinearMap.toContinuousLinearMap _).hasFDerivAt.congr_of_eventuallyEq ?_
    have h0 : S.cellNum 0 = S.size := (S.fineSize_cellNum (j := 0) (by omega)).symm
    filter_upwards [eventually_logField_expField hG 1] with B hB
    funext c
    rw [LinearMap.coe_toContinuousLinearMap', S.levelAverage_zero_apply _ h0, ← congrFun hB]
    simp only [logField_apply, Pi.one_apply, _root_.inv_one, mul_one,
      S.fieldAverage_zero_apply hr _ h0]
  | succ i ih =>
    have hi' : i < S.mT + S.k := by omega
    have ih := ih (by omega)
    have h0 : logField hG 1 (fieldAverage S hr i (by omega) (expField hG 1 0)) = 0 := by simp
    have hstep := hasFDerivAt_logField_blockAverage_expField (m := S.cellNum (i + 1)) hG hr S.odd_L
    rw [← map_zero (formCast (LieSpace hG) (S.L_mul_cellNum_succ hi').symm), ← h0] at hstep
    refine ((hstep.comp 0 ((formCast (LieSpace hG)
      (S.L_mul_cellNum_succ hi').symm).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp 0
        ih)).congr_of_eventuallyEq
          (S.eventuallyEq_logField_fieldAverage_succ hG hr hi)).congr_fderiv ?_
    ext B : 1
    exact LinearMap.congr_fun (S.step_comp_op_averageStencil hG hi') B

end Derivative

end Scales

end CoreLean.WilsonLoop
