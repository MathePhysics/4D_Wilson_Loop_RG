module

public import CoreLean.BlockHolonomiesII
public import CoreLean.CochainPoincare
public import CoreLean.RelativeAverageTrivial
public import CoreLean.RetainedUnitLatticeG2Bound
public import CoreLean.RetainedUnitPairBox
public import CoreLean.WilsonLoop.Core.AxialTree
public import CoreLean.WilsonLoop.Core.Circulation

/-!
# The averages of a form over the lines of a block and the straight line sum

The linear part of the average of `e^{iB}` at a bond `(y, y')` is the mean over the block of the sums of `B` along the paths `y → x → x' → y'`; it differs from the sum of `B` along
the straight line from `y` to `y'` by a mean of circulations of `B` along closed paths in the two blocks. A form on a box is a gradient up to a form which is bounded by its
curvature in the box, and the circulations of a gradient vanish (Core, `lem:box-tree-values`(ii), the comparison of the values of two layers).

* `exists_potential_of_box`: a form on a box of the torus is a gradient up to its curvature.
* `sq_norm_lineAverage_sub_le`: the comparison of the average with the straight line.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RelativeAverage AxialReference BlockPaths LatticePaths BlockHolonomies RegularAverages

local notation "pt" => CoreLean.pt

section Potential

variable {E : Type*} [NormedAddCommGroup E] {m : ℕ} [NeZero m] {x₀ : Site m} {ℓv : Fin 4 → ℕ}

/-- The form in the coordinates of a box. -/
def boxCoch (x₀ : Site m) (A : Fin 4 × Site m → E) : Cochain.Coch E := fun μ a b c d => A (μ, pt x₀ ![a, b, c, d])

theorem pt_mv (v : Fin 4 → ℕ) (μ : Fin 4) :
    pt x₀ ![v 0 + if μ = 0 then 1 else 0, v 1 + if μ = 1 then 1 else 0, v 2 + if μ = 2 then 1 else 0, v 3 + if μ = 3 then 1 else 0] = pt x₀ v + unit m μ := by
  rw [pt_add_unit]
  congr 1
  funext i
  fin_cases μ <;> fin_cases i <;> simp [Function.update]

theorem vec_eta (v : Fin 4 → ℕ) : ![v 0, v 1, v 2, v 3] = v := by funext i; fin_cases i <;> rfl

/-- The curvature of a form in one plane of a box. -/
theorem plaq_boxCoch_le (hℓ : ∀ i, ℓv i < m) (A : Fin 4 × Site m → E) {μ ν : Fin 4} (hμν : μ < ν) :
    Cochain.plaq (boxCoch x₀ A) ℓv μ ν ≤ ∑ p ∈ (plaquettesIn (Cubes.box x₀ ℓv)).filter (fun p => p.2 = (μ, ν)), ‖bondCurvature A p.2.1 p.2.2 p.1‖ ^ 2 := by
  classical
  let r : Fin 4 → ℕ := fun i => ℓv i - if μ = i ∨ ν = i then 1 else 0
  let s : Finset (ℕ × ℕ × ℕ × ℕ) := range (r 0) ×ˢ range (r 1) ×ˢ range (r 2) ×ˢ range (r 3)
  let w : ℕ × ℕ × ℕ × ℕ → Fin 4 → ℕ := fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  let φ : ℕ × ℕ × ℕ × ℕ → Site m × Fin 4 × Fin 4 := fun q => (pt x₀ (w q), μ, ν)
  have hw : ∀ q ∈ s, ∀ i, w q i < r i := fun q hq i => by
    simp only [s, mem_product, mem_range] at hq
    fin_cases i
    exacts [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]
  have hr : ∀ i, r i ≤ ℓv i := fun i => Nat.sub_le _ _
  have hwm : ∀ q ∈ s, ∀ i, w q i < m := fun q hq i => ((hw q hq i).trans_le (hr i)).trans (hℓ i)
  have h1 : Cochain.plaq (boxCoch x₀ A) ℓv μ ν = ∑ q ∈ s, ‖bondCurvature A μ ν (pt x₀ (w q))‖ ^ 2 := by
    simp only [Cochain.plaq, s, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    have hm1 := pt_mv (x₀ := x₀) ![a, b, c, d] μ
    have hm2 := pt_mv (x₀ := x₀) ![a, b, c, d] ν
    simp only [Cochain.circ, Cochain.mv, boxCoch]
    change ‖A (μ, pt x₀ ![a, b, c, d]) + A (ν, pt x₀ ![a + if μ = 0 then 1 else 0, b + if μ = 1 then 1 else 0, c + if μ = 2 then 1 else 0, d + if μ = 3 then 1 else 0]) -
      A (μ, pt x₀ ![a + if ν = 0 then 1 else 0, b + if ν = 1 then 1 else 0, c + if ν = 2 then 1 else 0, d + if ν = 3 then 1 else 0]) - A (ν, pt x₀ ![a, b, c, d])‖ ^ 2 = _
    erw [hm1, hm2]
    congr 2
    change _ = (A (ν, pt x₀ ![a, b, c, d] + unit m μ) - A (ν, pt x₀ ![a, b, c, d])) - (A (μ, pt x₀ ![a, b, c, d] + unit m ν) - A (μ, pt x₀ ![a, b, c, d]))
    abel
  have hinj : Set.InjOn φ s := fun q hq q' hq' h => by
    have h2 : pt x₀ (w q) = pt x₀ (w q') := congrArg Prod.fst h
    have h3 : w q = w q' := funext fun i => by rw [← val_pt_sub (x₀ := x₀) (hwm q hq) i, h2, val_pt_sub (hwm q' hq') i]
    have e0 := congrFun h3 0; have e1 := congrFun h3 1; have e2 := congrFun h3 2; have e3 := congrFun h3 3
    exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
  rw [h1, ← sum_image (f := fun p : Site m × Fin 4 × Fin 4 => ‖bondCurvature A p.2.1 p.2.2 p.1‖ ^ 2) hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => sq_nonneg _
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
  have hb := hw q hq
  have hin : InBox ℓv (w q) := fun i => (hb i).trans_le (hr i)
  have hμ : w q μ + 1 < ℓv μ := by have := hb μ; simp only [r, true_or, ite_true] at this; omega
  have hν : w q ν + 1 < ℓv ν := by have := hb ν; simp only [r, or_true, ite_true] at this; omega
  have hin' : InBox ℓv (Function.update (w q) μ (w q μ + 1)) := fun i => by
    by_cases hi : i = μ
    · subst hi; rwa [Function.update_self]
    · rw [Function.update_of_ne hi]; exact hin i
  refine mem_filter.2 ⟨mem_plaquettesIn.2 ⟨hμν, fun c hc => ?_⟩, rfl⟩
  simp only [φ, plaqCorners, mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact (pt_mem_box_iff (hwm q hq)).2 hin
  · exact (pt_add_unit_mem_box_iff hℓ hin μ).2 hμ
  · exact (pt_add_unit_mem_box_iff hℓ hin ν).2 hν
  · rw [pt_add_unit]
    refine (pt_add_unit_mem_box_iff hℓ hin' ν).2 ?_
    rwa [Function.update_of_ne hμν.ne']

theorem Ptot_boxCoch_le (hℓ : ∀ i, ℓv i < m) (A : Fin 4 × Site m → E) :
    Cochain.Ptot (boxCoch x₀ A) ℓv ≤ curvatureEnergyOn A (plaquettesIn (Cubes.box x₀ ℓv)) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : Fin 4 × Fin 4 → ℝ, g = fun π => ∑ p ∈ (plaquettesIn (Cubes.box x₀ ℓv)).filter (fun p => p.2 = π), ‖bondCurvature A p.2.1 p.2.2 p.1‖ ^ 2 := ⟨_, rfl⟩
  have h1 : curvatureEnergyOn A (plaquettesIn (Cubes.box x₀ ℓv)) = ∑ π, g π := by
    rw [hg, curvatureEnergyOn, sum_fiberwise]
  have h2 : ∑ π ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)), g π ≤ ∑ π, g π :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun π _ _ => by rw [hg]; exact sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ∑ π ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)), g π =
      g (0, 1) + g (0, 2) + g (0, 3) + g (1, 2) + g (1, 3) + g (2, 3) := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    ring
  have h4 : ∀ {μ ν : Fin 4}, μ < ν → Cochain.plaq (boxCoch x₀ A) ℓv μ ν ≤ g (μ, ν) := fun h => by rw [hg]; exact plaq_boxCoch_le hℓ A h
  rw [h1]
  refine le_trans ?_ (h3 ▸ h2)
  unfold Cochain.Ptot
  linarith only [h4 (show (0 : Fin 4) < 1 by decide), h4 (show (0 : Fin 4) < 2 by decide), h4 (show (0 : Fin 4) < 3 by decide),
    h4 (show (1 : Fin 4) < 2 by decide), h4 (show (1 : Fin 4) < 3 by decide), h4 (show (2 : Fin 4) < 3 by decide)]

/-- **A form on a box is a gradient up to its curvature** (Core, `lem:axial-poincare`). -/
theorem exists_potential_of_box (hℓ : ∀ i, ℓv i < m) {K : ℕ} (hK : ∀ i, ℓv i ≤ K) (A : Fin 4 × Site m → E) :
    ∃ g : Site m → E, ∀ b ∈ bondsIn (Cubes.box x₀ ℓv),
      ‖A b - (g (b.2 + unit m b.1) - g b.2)‖ ^ 2 ≤ 3 * K * curvatureEnergyOn A (plaquettesIn (Cubes.box x₀ ℓv)) := by
  obtain ⟨F, hF⟩ : ∃ F, F = boxCoch x₀ A := ⟨_, rfl⟩
  refine ⟨fun z => Cochain.kap F (z 0 - x₀ 0).val (z 1 - x₀ 1).val (z 2 - x₀ 2).val (z 3 - x₀ 3).val, ?_⟩
  rintro ⟨μ, z⟩ hb
  obtain ⟨hz, hz'⟩ := mem_bondsIn.1 hb
  obtain ⟨v, hv, hvm, rfl⟩ := exists_pt_eq_of_mem_box hz
  have hv' : v μ + 1 < ℓv μ := (pt_add_unit_mem_box_iff hℓ hv μ).1 hz'
  have hum : ∀ i, Function.update v μ (v μ + 1) i < m := fun i => by
    by_cases hi : i = μ
    · subst hi; rw [Function.update_self]; exact hv'.trans (hℓ _)
    · rw [Function.update_of_ne hi]; exact hvm i
  have hP := mul_le_mul_of_nonneg_left (hF ▸ Ptot_boxCoch_le (x₀ := x₀) hℓ A) (show (0 : ℝ) ≤ 3 * K by positivity)
  refine le_trans ?_ hP
  have hA : A (μ, pt x₀ v) = F μ (v 0) (v 1) (v 2) (v 3) := by rw [hF, boxCoch, vec_eta]
  dsimp only
  rw [pt_add_unit, hA]
  simp only [val_pt_sub hum, val_pt_sub hvm]
  have h0 : 0 ≤ 3 * (K : ℝ) * Cochain.Ptot F ℓv := by
    have hq := Cochain.plaq_nonneg F ℓv
    have h1 := hq 0 1; have h2 := hq 0 2; have h3 := hq 0 3; have h4 := hq 1 2; have h5 := hq 1 3; have h6 := hq 2 3
    unfold Cochain.Ptot
    positivity
  have h1 := hv 0; have h2 := hv 1; have h3 := hv 2; have h4 := hv 3
  fin_cases μ
  · exact Cochain.bound0 F ℓv hK hv' h2 h3 h4
  · exact Cochain.bound1 F ℓv hK h1 hv' h3 h4
  · exact Cochain.bound2 F ℓv hK h1 h2 hv' h4
  · refine le_trans (le_of_eq ?_) h0
    have := Cochain.bound3 F (v 0) (v 1) (v 2) (v 3)
    simpa [Function.update] using this

end Potential

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Loops

variable {n : ℕ} [NeZero n]

/-- The sum of a gradient along a path. -/
theorem BsumL_gradient (g : Site n → Mat) : ∀ (γ : List (CoreLean.Bond n)) (z : Site n), LatticePaths.Chain z γ →
    BsumL (N := N) γ (fun σ w => g (w + unit n σ) - g w) = g (endpt z γ) - g z
  | [], z, _ => by simp [BsumL, endpt]
  | b :: γ, z, h => by
    obtain ⟨h1, h2⟩ := h
    rw [BsumL_cons, add_apply, BsumL_gradient g γ _ h2]
    obtain ⟨w, σ, s⟩ := b
    subst h1
    cases s <;> simp [bondL, endpt, CoreLean.Bond.plus]

theorem exists_of_mem_seg_true {σ : Fin 4} : ∀ (k : ℕ) (z : Site n), ∀ t ∈ seg σ true z k, ∃ i < k, t.site = z + i • unit n σ ∧ t.plus = z + (i + 1) • unit n σ
  | 0, _, _, ht => by simp [seg] at ht
  | k + 1, z, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨0, k.succ_pos, by simp, by simp [CoreLean.Bond.plus]⟩
    · obtain ⟨i, hi, h1, h2⟩ := exists_of_mem_seg_true k _ t ht
      refine ⟨i + 1, by omega, ?_, ?_⟩
      · rw [h1, add_nsmul, one_nsmul]; simp only [dvec, ite_true]; abel
      · rw [h2, succ_nsmul (unit n σ) (i + 1)]; simp only [dvec, ite_true]; abel

theorem norm_le_of_four {E : Type*} [NormedAddCommGroup E] {a b c d a' b' c' d' : E} {α β γ δ : ℝ} (ha : ‖a - a'‖ ≤ α) (hb : ‖b - b'‖ ≤ β) (hc : ‖c - c'‖ ≤ γ)
    (hd : ‖d - d'‖ ≤ δ) (h : a' + b' - c' - d' = 0) : ‖a + b - c - d‖ ≤ α + β + γ + δ := by
  have h1 : a + b - c - d = (a - a') + (b - b') - (c - c') - (d - d') + (a' + b' - c' - d') := by abel
  rw [h1, h, add_zero]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)) hd)

/-- The box of the two blocks of a bond of the coarser lattice. -/
def bondBlocks (y : Site n) (μ : Fin 4) (h : ℕ) : Finset (Site n) :=
  Cubes.box (ofs y fun _ => -(h : ℤ)) (fun i => if i = μ then 2 * (2 * h + 1) else 2 * h + 1)

variable {y : Site n} {μ : Fin 4} {h : ℕ}

theorem ofs_mem_bondBlocks (hn : 4 * h + 2 < n) {v : Fin 4 → ℤ} (hv : ∀ i, -(h : ℤ) ≤ v i ∧ v i ≤ h + if i = μ then 2 * h + 1 else 0) : ofs y v ∈ bondBlocks y μ h := by
  refine Cubes.mem_box.2 fun i => Cubes.mem_arc.2 ?_
  have h1 : ofs y v i - ofs y (fun _ => -(h : ℤ)) i = (((v i + h).toNat : ℕ) : ZMod n) := by
    have h2 : (((v i + h).toNat : ℕ) : ℤ) = v i + h := Int.toNat_of_nonneg (by linarith only [(hv i).1])
    have h3 : (((v i + h).toNat : ℕ) : ZMod n) = ((v i + h : ℤ) : ZMod n) := by rw [← h2]; push_cast; rfl
    rw [h3]
    simp [ofs]
  have h4 := hv i
  have h5 : (v i + h).toNat < if i = μ then 2 * (2 * h + 1) else 2 * h + 1 := by split_ifs at h4 ⊢ <;> omega
  rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (h5.trans_le (by split_ifs <;> omega))]
  exact h5

theorem mem_bondBlocks_of_Bm (hn : 4 * h + 2 < n) {z : Site n} (hz : Bm y h z ∨ Bm (cPlus y μ h) h z) : z ∈ bondBlocks y μ h := by
  have key : ∀ x : Site n, z = ofs x (rep x h z) := fun x => by
    funext i
    simp only [ofs, Pi.add_apply, rep_cast]
    abel
  rcases hz with hz | hz
  · rw [key y]
    exact ofs_mem_bondBlocks hn fun i => by have h1 := (hz i).1; have h2 := (hz i).2; split_ifs <;> constructor <;> omega
  · rw [key (cPlus y μ h), cPlus, LatticePaths.ofs_ofs]
    refine ofs_mem_bondBlocks hn fun i => ?_
    have := hz i
    rw [cPlus] at this
    generalize rep (ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))) h z = r at this ⊢
    by_cases hi : i = μ
    · subst hi; simp only [Pi.add_apply, Pi.single_eq_same, ite_true]; push_cast; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, hi, ite_false]; omega

/-- The sum of a form along a path in the two blocks which is a gradient up to `ρ`. -/
theorem norm_BsumL_sub_gradient_le [NeZero N] {B : Form1 N n} {g : Site n → Mat} {W : Finset (Site n)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hB : ∀ b ∈ bondsIn W, ‖B b.1 b.2 - (g (b.2 + unit n b.1) - g b.2)‖ ≤ ρ) {γ : List (CoreLean.Bond n)} (hγ : ∀ t ∈ γ, t.site ∈ W ∧ t.plus ∈ W) {z : Site n}
    (hc : LatticePaths.Chain z γ) : ‖BsumL (N := N) γ B - (g (endpt z γ) - g z)‖ ≤ γ.length * ρ := by
  classical
  have h1 : BsumL (N := N) γ B - (g (endpt z γ) - g z) =
      BsumL (N := N) γ (RetainedUnit.restP (fun x => x ∈ W) (B - fun σ w => g (w + unit n σ) - g w)) := by
    rw [RetainedUnit.BsumL_local γ (fun x => x ∈ W) hγ, map_sub, BsumL_gradient g γ z hc]
  rw [h1]
  refine (RetainedUnit.norm_BsumL_le γ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (pi_norm_le_iff_of_nonneg hρ).2 fun σ => (pi_norm_le_iff_of_nonneg hρ).2 fun w => ?_
  simp only [RetainedUnit.restP, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hw
  · exact hB (σ, w) (mem_bondsIn.2 hw)
  · rwa [norm_zero]

/-- **The mean of the sums over the lines of a block, with the paths to them, and the sum along the straight line** (Core, `lem:box-tree-values`(ii)): their difference is a mean of
circulations in the two blocks. -/
theorem sq_norm_lineAverage_sub_le [NeZero N] (hn : 4 * h + 2 < n) (y : Site n) (μ : Fin 4) (B : Form1 N n) :
    ‖siteL (N := N) y h B - siteL (N := N) (cPlus y μ h) h B + TsumL (N := N) y μ h B - BsumL (N := N) (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) B‖ ^ 2 ≤
      216 * (2 * h + 1 : ℝ) ^ 3 * curvatureEnergyOn (fun b => B b.1 b.2) (plaquettesIn (bondBlocks y μ h)) := by
  classical
  obtain ⟨En, hEn⟩ : ∃ En, En = curvatureEnergyOn (fun b => B b.1 b.2) (plaquettesIn (bondBlocks y μ h)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ En := hEn ▸ curvatureEnergyOn_nonneg _ _
  obtain ⟨g, hg⟩ := exists_potential_of_box (x₀ := ofs y fun _ => -(h : ℤ)) (ℓv := fun i => if i = μ then 2 * (2 * h + 1) else 2 * h + 1) (K := 2 * (2 * h + 1))
    (fun i => by split_ifs <;> omega) (fun i => by split_ifs <;> omega) (fun b => B b.1 b.2)
  change ∀ b ∈ bondsIn (bondBlocks y μ h), ‖B b.1 b.2 - (g (b.2 + unit n b.1) - g b.2)‖ ^ 2 ≤ 3 * ((2 * (2 * h + 1) : ℕ) : ℝ) * curvatureEnergyOn (fun b => B b.1 b.2)
    (plaquettesIn (bondBlocks y μ h)) at hg
  rw [← hEn] at hg ⊢
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.sqrt (3 * ((2 * (2 * h + 1) : ℕ) : ℝ) * En) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρ ▸ Real.sqrt_nonneg _
  have hB : ∀ b ∈ bondsIn (bondBlocks y μ h), ‖B b.1 b.2 - (g (b.2 + unit n b.1) - g b.2)‖ ≤ ρ := fun b hb => hρ ▸ Real.le_sqrt_of_sq_le (hg b hb)
  -- the four paths
  have hnd : ∀ (x : Pts h) (Γ : Ords (offP h x)), (ordG h x Γ).Nodup := fun x Γ => (ordG_perm h x Γ).nodup_iff.2 (by decide)
  have hst : ∀ (w : Site n), (∀ z, Bm w h z → z ∈ bondBlocks y μ h) → ∀ (x : Pts h) (Γ : Ords (offP h x)),
      ‖BsumL (N := N) (stair w (offP h x) (ordG h x Γ) 0) B - (g (ofs w (offP h x)) - g w)‖ ≤ 4 * h * ρ := fun w hw x Γ => by
    obtain ⟨hc, he⟩ := chain_endpt_stair w (offP h x) (ordG h x Γ) 0
    rw [LatticePaths.ofs_zero] at hc he
    rw [zero_add, offs_perm _ (ordG_perm h x Γ)] at he
    have h1 := norm_BsumL_sub_gradient_le hρ0 hB (γ := stair w (offP h x) (ordG h x Γ) 0)
      (fun t ht => (stair_in_block (by omega) (offP_inM h x) _ (hnd x Γ) t ht).imp (hw _) (hw _)) hc
    rw [he] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hρ0)
    exact_mod_cast length_stair_le w (offP_inM h x) (ordG_perm h x Γ)
  have hsg : ∀ v : Fin 4 → ℤ, InM h v → ‖BsumL (N := N) (segZ μ (ofs y v) ((2 * h + 1 : ℕ) : ℤ)) B - (g (ofs (cPlus y μ h) v) - g (ofs y v))‖ ≤ (2 * h + 1) * ρ := fun v hv => by
    have he : endpt (ofs y v) (segZ μ (ofs y v) ((2 * h + 1 : ℕ) : ℤ)) = ofs (cPlus y μ h) v := by
      rw [endpt_segZ, ← ofs_add_single, cPlus, LatticePaths.ofs_ofs, add_comm]
    have hpos : ∀ i ≤ 2 * h + 1, ofs y v + i • unit n μ ∈ bondBlocks y μ h := fun i hi => by
      rw [← natCast_zsmul, ← ofs_add_single]
      refine ofs_mem_bondBlocks hn fun σ => ?_
      have := hv σ
      by_cases hσ : σ = μ
      · subst hσ; simp only [Pi.add_apply, Pi.single_eq_same, ite_true]; omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hσ, hσ, ite_false]; omega
    have hs : segZ μ (ofs y v) ((2 * h + 1 : ℕ) : ℤ) = seg μ true (ofs y v) (2 * h + 1) := by
      rw [segZ_eq, Int.natAbs_natCast, sgn, decide_eq_true (Int.natCast_nonneg _)]
    have h1 := norm_BsumL_sub_gradient_le hρ0 hB (γ := segZ μ (ofs y v) ((2 * h + 1 : ℕ) : ℤ)) (fun t ht => by
      rw [hs] at ht
      obtain ⟨i, hi, h1, h2⟩ := exists_of_mem_seg_true _ _ t ht
      rw [h1, h2]
      exact ⟨hpos i hi.le, hpos (i + 1) hi⟩) (chain_segZ μ (ofs y v) _)
    rw [he, length_segZ] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Int.natAbs_natCast]; push_cast; ring
  -- the loops
  have hloop : ∀ (x : Pts h) (Γ Γ' : Ords (offP h x)), ‖BsumL (N := N) (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') B‖ ≤
      6 * (2 * h + 1) * ρ := fun x Γ Γ' => by
    have a1 := hst y (fun z hz => mem_bondBlocks_of_Bm hn (.inl hz)) x Γ
    have a2 := hst (cPlus y μ h) (fun z hz => mem_bondBlocks_of_Bm hn (.inr hz)) x Γ'
    have a3 := hsg (offP h x) (offP_inM h x)
    have a4 := hsg 0 (fun σ => by simp)
    rw [LatticePaths.ofs_zero, LatticePaths.ofs_zero] at a4
    rw [BsumL_lpath]
    simp only [add_apply, sub_apply]
    refine (norm_le_of_four a1 a3 a2 a4 ?_).trans ?_
    · abel
    · have : 0 ≤ ρ := hρ0
      linarith only [this]
  have hsum : siteL (N := N) y h B - siteL (N := N) (cPlus y μ h) h B + TsumL (N := N) y μ h B - BsumL (N := N) (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) B =
      ∑ x : Pts h, ∑ Γ : Ords (offP h x), ∑ Γ' : Ords (offP h x), Average.wt (fun x : Pts h => Ords (offP h x)) (fun x : Pts h => Ords (offP h x)) x •
        BsumL (N := N) (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') B := by
    have := congrArg (fun T : Form1 N n →L[ℂ] Mat => T B) (sum_wt_loops (N := N) y μ h)
    simpa using this.symm
  have hle : ‖siteL (N := N) y h B - siteL (N := N) (cPlus y μ h) h B + TsumL (N := N) y μ h B - BsumL (N := N) (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) B‖ ≤ 6 * (2 * h + 1) * ρ := by
    rw [hsum]
    have hw := wt_sum_norm (ι := Pts h) (P := fun x : Pts h => Ords (offP h x)) (by rw [card_pts]; positivity) (fun x => card_ords_pos _)
    calc _ ≤ ∑ x : Pts h, ∑ _Γ : Ords (offP h x), ∑ _Γ' : Ords (offP h x), ‖Average.wt (fun x : Pts h => Ords (offP h x)) (fun x : Pts h => Ords (offP h x)) x‖ *
          (6 * (2 * h + 1) * ρ) := norm_sum_le_of_le _ fun x _ => norm_sum_le_of_le _ fun Γ _ => norm_sum_le_of_le _ fun Γ' _ => by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hloop x Γ Γ') (norm_nonneg _)
      _ = 6 * (2 * h + 1) * ρ := by simp only [← sum_mul]; rw [hw, one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (le_of_eq ?_)
  rw [mul_pow, hρ, Real.sq_sqrt (by positivity)]
  push_cast
  ring

end Loops

end CoreLean.WilsonLoop
