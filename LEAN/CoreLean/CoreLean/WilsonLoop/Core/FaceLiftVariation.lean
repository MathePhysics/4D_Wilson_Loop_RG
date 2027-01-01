module

public import CoreLean.StraightExtension
public import CoreLean.WilsonLoop.Core.LiftGauge

/-!
# The covariant differences of the lift of a datum across one face

Core, the proof of `lem:cut-source-size`: for a configuration `V = e^{iX}` with small `X` of small differences, the lift of a datum `Z` on the bond `c` has the value `L Z` on each bond which crosses the face, up to the transports. Its covariant differences along the face are small inside the face, and at the edge of the face they are the covariant difference of the data on the two neighbouring bonds.

* `RelativeAverage.exists_norm_faceLift_sub_le`: the values near the trivial configuration.
* `RelativeAverage.isTransCovariantAt_UX`: the transports are covariant under a complex gauge transformation near `1`.
* `RelativeAverage.exists_norm_faceLift_variation_le`: the covariant differences.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RelativeAverage

open LatticePaths BlockPaths AxialReference RegularAverages AverageHolo AxialRegular RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The two blocks of the bonds at `y` and at `y + (2h + 1)e_ν` lie in the cube. -/
theorem InLiftBox.of_block {n : ℕ} [NeZero n] {y y' z : Site n} {h : ℕ} {μ : Fin 4} {w : Fin 4 → ℤ} (hn : 4 * h + 2 ≤ n) (hy : y' = ofs y w) (hw : ∀ σ, 0 ≤ w σ ∧ w σ ≤ 2 * h + 1) (hμ : w μ = 0) (hz : Bm y' h z ∨ Bp y' h μ z) : InLiftBox y h z := by
  have hv (σ : Fin 4) : -(h : ℤ) ≤ rep y' h z σ ∧ w σ + rep y' h z σ ≤ 3 * h + 1 := by
    have h₁ := hw σ
    rcases hz with hz | hz
    · have := hz σ
      omega
    · by_cases hσ : σ = μ
      · have := (hz σ).2 hσ
        rw [hσ, hμ]
        rw [hσ] at this
        omega
      · have := (hz σ).1 hσ
        omega
  have he : z = ofs y (w + rep y' h z) := by rw [← GridMaps.ofs_ofs, ← hy, StraightExtension.ofs_rep]
  have hr : rep y h z = w + rep y' h z := by
    nth_rw 1 [he]
    exact rep_ofs y h fun σ ↦ by
      have h₁ := hv σ
      have h₂ := hw σ
      rw [Pi.add_apply]
      omega
  intro σ
  rw [hr]
  exact (hv σ).2

/-- **The lift of a datum near the trivial configuration** (Core, `lem:cut-source-size`): on a bond which crosses the face it is within `C a‖Z‖` of `L Z`, for a configuration within `a ≤ c` of `1` on the bonds of the two blocks. -/
theorem exists_norm_faceLift_sub_le [NeZero N] (h : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 2 ≤ n → ∀ (W : Config N n) (y : Site n) (μ : Fin 4) {a : ℝ},
    (∀ ν z, BoxBond y h μ ν z → ‖(W ν z : Mat) - 1‖ ≤ a) → 0 ≤ a → a ≤ c → ∀ (Z : Mat) (x : Pts h), offP h x μ = h →
      ‖faceLift W y μ h Z μ (ofs y (offP h x)) - ((2 * h + 1 : ℕ) : ℂ) • Z‖ ≤ C * a * ‖Z‖ := by
  classical
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := exists_norm_faceMean_sub_le_mul (N := N) h
  have hL := Lr_pos h
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2048 * (h + 1) := ⟨_, rfl⟩
  have hT₀ : 0 < T := by rw [hT]; positivity
  refine ⟨min (min c₁ (1 / (C₁ + 1))) (1 / (131072 * (h + 1))), Lr h * (16 * T + C₁), by positivity, by positivity, fun {n} _ hn W y μ a hW ha hac Z x hx ↦ ?_⟩
  have ha₁ : a ≤ c₁ := hac.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha₂ : C₁ * a ≤ 1 := by
    have h₂ : a ≤ 1 / (C₁ + 1) := hac.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h₃ := (le_div_iff₀ (by linarith only [hC₁])).1 h₂
    linarith only [h₃, ha]
  have ha₃ : (h + 1) * a ≤ 1 / 131072 := by
    have h₂ : a ≤ 1 / (131072 * (h + 1)) := hac.trans (min_le_right _ _)
    have h₃ : (h + 1 : ℝ) * (1 / (131072 * (h + 1))) = 1 / 131072 := by field_simp
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans h₃.le
  -- the configuration, continued by `1`
  obtain ⟨W', hW'⟩ : ∃ W' : Config N n, W' = fun ν z ↦ if BoxBond y h μ ν z then W ν z else 1 := ⟨_, rfl⟩
  have hWW : faceLift W y μ h = faceLift W' y μ h := faceLift_congr hn fun ν z hz ↦ by rw [hW']; exact (ite_eq_left hz).symm
  have hW'a (ν : Fin 4) (z : Site n) : ‖(W' ν z : Mat) - 1‖ ≤ a := by
    rw [hW']
    by_cases hz : BoxBond y h μ ν z
    · simp only [hz, ↓reduceIte]
      exact hW ν z hz
    · simp only [hz, ↓reduceIte, Units.val_one, sub_self, norm_zero]
      exact ha
  obtain ⟨Y, hY⟩ : ∃ Y : Mat, Y = Ring.inverse (faceMean W' y μ h) Z := ⟨_, rfl⟩
  have hYZ : ‖Y - Z‖ ≤ C₁ * a * ‖Z‖ := by rw [hY]; exact (h₁ hn W' y μ hW'a ha₁ Z).2
  have hYn : ‖Y‖ ≤ 2 * ‖Z‖ := by
    have h₂ := norm_le_norm_add_norm_sub' Y Z
    have h₃ := mul_le_mul_of_nonneg_right ha₂ (norm_nonneg Z)
    linarith only [h₂, h₃, hYZ]
  have hTa : ‖Ad (trans W' y h x)⁻¹ Y - Y‖ ≤ 8 * (T * a) * ‖Y‖ := by
    have h₂ : ‖(trans W' y h x : Mat) - 1‖ ≤ T * a := by
      rw [hT]
      exact (analyticAt_trans_near_one (E := ℂ) (V := fun _ ↦ W') (e₀ := 0) (y := y) hn ha ha₃ (fun ν z _ _ ↦ ⟨analyticAt_const, hW'a ν z⟩) x).2
    have h₃ : T * a ≤ 1 / 4 := by rw [hT]; linarith only [ha₃]
    have h₄ : ‖(((trans W' y h x)⁻¹ : GLN) : Mat) - 1‖ ≤ 2 * (T * a) := Units.norm_inv_sub_one_le_two_mul _ h₂ (by linarith only [h₃])
    exact (WilsonLoop.norm_Ad_sub_le_of_near (by linarith only [h₃]) h₄ Y).trans_eq (by ring)
  have hval : faceLift W y μ h Z μ (ofs y (offP h x)) = ((2 * h + 1 : ℕ) : ℂ) • Ad (trans W' y h x)⁻¹ Y := by
    rw [hWW, hY]
    exact faceLift₀_apply_ofs (by omega) W' y (Ring.inverse (faceMean W' y μ h) Z) hx
  rw [hval, ← smul_sub, norm_smul, Complex.norm_natCast, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hL.le
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (Ad (trans W' y h x)⁻¹ Y) Y Z
  have h₃ := mul_le_mul_of_nonneg_left hYn (by positivity : 0 ≤ 8 * (T * a))
  linarith only [h₂, h₃, hTa, hYZ]

/-- **The transports are covariant under a complex gauge transformation near `1`** (Core, `prop:relative-average`(ii)), at the configuration `e^{iX}` for small `X`. -/
theorem isTransCovariantAt_UX {n : ℕ} [NeZero n] {h : ℕ} {X : Form1 N n} {u : Site n → GLN} {y : Site n} (hX : 4 * h * ‖X‖ ≤ 1 / 16384) (hu : ‖(u y : Mat) - 1‖ ≤ 1 / 4) [NeZero N] : IsTransCovariantAt (UX X) u y h := by
  refine isTransCovariantAt_of_norm_Ad_le (fun Z ↦ ?_) fun x i ↦ ?_
  · have h₁ := WilsonLoop.norm_Ad_sub_le_of_near (by norm_num) hu Z
    have h₂ := norm_le_norm_add_norm_sub' (Ad (u y) Z) Z
    linarith only [h₁, h₂]
  · have h₁ (Γ : Ords (offP h x)) : ‖(holG (UX X) y h x Γ : Mat) - 1‖ ≤ 1 / 8192 := by
      have h₂ := W2_hol_sub_one X 0 (stair y (offP h x) (ordG h x Γ) 0)
      rw [W2, RelativeAverage.moveC_zero, norm_zero, add_zero] at h₂
      have h₃ : ((stair y (offP h x) (ordG h x Γ) 0).length : ℝ) * ‖X‖ ≤ 1 / 16384 := (mul_le_mul_of_nonneg_right (RetainedUnit.length_stair_le y h x Γ) (norm_nonneg X)).trans hX
      have h₄ : 0 ≤ ((stair y (offP h x) (ordG h x Γ) 0).length : ℝ) * ‖X‖ := by positivity
      have h₅ := exp_small_bound h₄ (by linarith only [h₃])
      have h₆ : (((stair y (offP h x) (ordG h x Γ) 0).length : ℝ) * ‖X‖) ^ 2 ≤ (1 / 16384) ^ 2 := pow_le_pow_left₀ h₄ h₃ 2
      exact h₂.trans (by linarith only [h₃, h₅, h₆])
    have h₂ := quot_sub_one_le (by norm_num) (h₁ (enumG h x i)) (h₁ (firstG h x))
    have h₃ : 2 * (1 / 8192 : ℝ) / (1 - 1 / 8192) = 2 / 8191 := by norm_num
    rw [h₃] at h₂
    unfold expsG
    rw [norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
    exact (RegularAverages.norm_LogM_le (h₂.trans (by norm_num))).trans (by linarith only [h₂])

/-- **The covariant differences of the lift across one face** (Core, `lem:cut-source-size`), for `V = e^{iX}` with `‖X‖ ≤ η` and differences at most `δ`: the size of the lift; its covariant difference in a direction along the face, inside the face; and at the edge of the face, where the next bond belongs to the face of the neighbouring bond with the datum `Z'`. -/
theorem exists_norm_faceLift_variation_le [NeZero N] (h : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 3 ≤ n → ∀ (X : Form1 N n) (y : Site n) {η δ : ℝ}, ‖X‖ ≤ η → (∀ ν κ z, ‖X ν (z + unit n κ) - X ν z‖ ≤ δ) → η ≤ c → δ ≤ c →
    ∀ (μ : Fin 4) (Z : Mat) (x : Pts h), offP h x μ = h →
      ‖faceLift (UX X) y μ h Z μ (ofs y (offP h x))‖ ≤ (1 + C * η) * (((2 * h + 1 : ℕ) : ℝ) * ‖Z‖) ∧
      ∀ ν, ν ≠ μ → (offP h x ν < h → ‖Ad (UX X ν (ofs y (offP h x))) (faceLift (UX X) y μ h Z μ (ofs y (offP h x) + unit n ν)) - faceLift (UX X) y μ h Z μ (ofs y (offP h x))‖ ≤ C * (δ + η ^ 2) * ‖Z‖) ∧
        (offP h x ν = h → ∀ Z' : Mat, ‖Ad (UX X ν (ofs y (offP h x))) (faceLift (UX X) (cPlus y ν h) μ h Z' μ (ofs y (offP h x) + unit n ν)) - faceLift (UX X) y μ h Z μ (ofs y (offP h x))‖ ≤
          (1 + C * η) * (((2 * h + 1 : ℕ) : ℝ) * ‖Ad (avgM (UX X) y ν h) Z' - Z‖) + C * (δ + η ^ 2) * (‖Z‖ + ‖Z'‖)) := by
  obtain ⟨K, hK₁, hKg⟩ := exists_liftGauge_near_one (N := N) h
  obtain ⟨c₁, C₁, hc₁, hC₁, hlift⟩ := exists_norm_faceLift_sub_le (N := N) h
  have hL := Lr_pos h
  have hL₁ : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hK₀ : 0 < K := by linarith only [hK₁]
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 8 * (Lr h + 1) + 2 * C₁ + 320 * Lr h ^ 2 := ⟨_, rfl⟩
  have hC₂₀ : 0 ≤ C₂ := by rw [hC₂]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min 1 (1 / (4 * K))) (min (min (c₁ / (2 * K)) (1 / (2 * K * (C₁ + 1)))) (min (1 / (2 * K * (1024 * Lr h))) (1 / (65536 * (h + 1))))) := ⟨_, rfl⟩
  have hc₀ : 0 < c := by rw [hc]; positivity
  have hcc₁ : c ≤ 1 := by rw [hc]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hcc₂ : 4 * K * c ≤ 1 := by
    have h₁ : c ≤ 1 / (4 * K) := by rw [hc]; exact (min_le_left _ _).trans (min_le_right _ _)
    have h₂ := (le_div_iff₀ (by positivity)).1 h₁
    linarith only [h₂]
  have hcc₃ : 2 * K * c ≤ c₁ := by
    have h₁ : c ≤ c₁ / (2 * K) := by rw [hc]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h₂ := (le_div_iff₀ (by positivity)).1 h₁
    linarith only [h₂]
  have hcc₄ : C₁ * (2 * K * c) ≤ 1 := by
    have h₁ : c ≤ 1 / (2 * K * (C₁ + 1)) := by rw [hc]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h₂ := (le_div_iff₀ (by positivity)).1 h₁
    have h₃ : 0 ≤ 2 * K * c := by positivity
    linarith only [h₂, h₃]
  have hcc₅ : 1024 * Lr h * (2 * K * c) ≤ 1 := by
    have h₁ : c ≤ 1 / (2 * K * (1024 * Lr h)) := by rw [hc]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h₂ := (le_div_iff₀ (by positivity)).1 h₁
    linarith only [h₂]
  have hcc₆ : 4 * h * c ≤ 1 / 16384 := by
    have h₁ : c ≤ 1 / (65536 * (h + 1)) := by rw [hc]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h₂ := (le_div_iff₀ (by positivity)).1 h₁
    linarith only [h₂, hc₀]
  clear hc
  refine ⟨c, 4 * K + 2 * C₁ + 2 * K * C₂, hc₀, by positivity, fun {n} _ hn X y η δ hX hδ hηc hδc μ Z x hx ↦ ?_⟩
  have hη₀ : 0 ≤ η := (norm_nonneg X).trans hX
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 0 y)
  have hηη : η ^ 2 ≤ η := by rw [sq]; exact mul_le_of_le_one_left hη₀ (hηc.trans hcc₁)
  have hn₂ : 4 * h + 2 ≤ n := by omega
  obtain ⟨hu₁, hu, hW⟩ := hKg hn X y hX hδ (by linarith only [hcc₂, mul_le_mul_of_nonneg_left hηc hK₀.le, mul_pos hK₀ hc₀])
  obtain ⟨u, hu₀⟩ : ∃ u : Site n → GLN, u = liftGauge X y h := ⟨_, rfl⟩
  rw [← hu₀] at hu₁ hu hW
  obtain ⟨V, hV⟩ : ∃ V : Config N n, V = UX X := ⟨_, rfl⟩
  rw [← hV] at hW ⊢
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = K * (δ + η ^ 2) := ⟨_, rfl⟩
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  have hac : a ≤ 2 * K * c := by
    rw [ha]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hηη, hηc, hδc] : δ + η ^ 2 ≤ 2 * c) hK₀.le).trans_eq (by ring)
  rw [← ha] at hW
  have ha₁ : a ≤ c₁ := hac.trans hcc₃
  have ha₂ : C₁ * a ≤ 1 := (mul_le_mul_of_nonneg_left hac hC₁).trans hcc₄
  have ha₃ : 1024 * Lr h * a ≤ 1 := (mul_le_mul_of_nonneg_left hac (by positivity)).trans hcc₅
  have ha₄ : a ≤ 1 / 2 := by linarith only [ha₃, mul_le_mul_of_nonneg_right hL₁ ha₀, ha₀]
  have hKη : K * η ≤ 1 / 4 := by linarith only [hcc₂, mul_le_mul_of_nonneg_left hηc hK₀.le]
  have hX₁ : 4 * h * ‖X‖ ≤ 1 / 16384 := (mul_le_mul_of_nonneg_left (hX.trans hηc) (by positivity)).trans hcc₆
  have hsmul (A : Mat) : ‖((2 * h + 1 : ℕ) : ℂ) • A‖ = Lr h * ‖A‖ := by rw [norm_smul, Complex.norm_natCast]
  obtain ⟨z, hz⟩ : ∃ z : Site n, z = ofs y (offP h x) := ⟨_, rfl⟩
  have hzM : Bm y h z := by rw [hz]; exact bm_ofs (y := y) hn₂ (offP_inM h x)
  have hzB : InLiftBox y h z := InLiftBox.of_block (w := 0) (μ := μ) hn₂ (GridMaps.ofs_zero y).symm (fun σ ↦ ⟨le_rfl, by rw [Pi.zero_apply]; positivity⟩) rfl (.inl hzM)
  -- the lift of a datum in the gauge, on a face in the cube
  have hface (y' : Site n) (w : Fin 4 → ℤ) (hy' : y' = ofs y w) (hw : ∀ σ, 0 ≤ w σ ∧ w σ ≤ 2 * h + 1) (hwμ : w μ = 0) (A : Mat) (x' : Pts h) (hx' : offP h x' μ = h) :
      ‖Ad (u (ofs y' (offP h x'))) (faceLift V y' μ h A μ (ofs y' (offP h x'))) - ((2 * h + 1 : ℕ) : ℂ) • Ad (u y') A‖ ≤ C₁ * a * ‖Ad (u y') A‖ := by
    have hy'B : InLiftBox y h y' := InLiftBox.of_block hn₂ hy' hw hwμ (.inl (by
      have := bm_ofs (h := h) (y := y') hn₂ (v := (0 : Fin 4 → ℤ)) fun σ ↦ by rw [Pi.zero_apply]; omega
      rwa [GridMaps.ofs_zero] at this))
    have h₁ : IsTransCovariantAt V u y' h := by rw [hV]; exact isTransCovariantAt_UX hX₁ ((hu y' hy'B).1.trans hKη)
    have h₂ : faceLift (V.gauge u) y' μ h (Ad (u y') A) μ (ofs y' (offP h x')) = Ad (u (ofs y' (offP h x'))) (faceLift V y' μ h A μ (ofs y' (offP h x'))) := congrFun (congrFun (faceLift_gauge (μ := μ) h₁ hn₂ A) μ) (ofs y' (offP h x'))
    rw [← h₂]
    exact hlift hn₂ (V.gauge u) y' μ (fun ν b hb ↦ hW ν b (InLiftBox.of_block hn₂ hy' hw hwμ hb.1)) ha₀ ha₁ (Ad (u y') A) x' hx'
  have hface₀ (A : Mat) (x' : Pts h) (hx' : offP h x' μ = h) : ‖Ad (u (ofs y (offP h x'))) (faceLift V y μ h A μ (ofs y (offP h x'))) - ((2 * h + 1 : ℕ) : ℂ) • A‖ ≤ C₁ * a * ‖A‖ := by
    have := hface y 0 (GridMaps.ofs_zero y).symm (fun σ ↦ ⟨le_rfl, by rw [Pi.zero_apply]; positivity⟩) rfl A x' hx'
    rwa [hu₁, Ad_one] at this
  rw [← hz]
  have hq₂ := hface₀ Z x hx
  rw [← hz] at hq₂
  obtain ⟨B, hB⟩ : ∃ B : Mat, B = faceLift V y μ h Z μ z := ⟨_, rfl⟩
  rw [← hB] at hq₂ ⊢
  -- back from the gauge
  have hback (A : Mat) : ‖Ad (u z)⁻¹ A‖ ≤ (1 + 4 * (K * η)) * ‖A‖ := by
    have h₁ := WilsonLoop.norm_Ad_sub_le_of_near (by linarith only [hKη]) (hu z hzB).2 A
    have h₂ := norm_le_norm_add_norm_sub' (Ad (u z)⁻¹ A) A
    linarith only [h₁, h₂]
  have hKη₀ : 0 ≤ K * η := by positivity
  have hstep (ν : Fin 4) (A : Mat) : ‖Ad (V ν z) A - B‖ ≤ (1 + 4 * (K * η)) * ‖Ad (V.gauge u ν z) (Ad (u (z + unit n ν)) A) - Ad (u z) B‖ := by
    have h₁ : Ad (V ν z) A - B = Ad (u z)⁻¹ (Ad (V.gauge u ν z) (Ad (u (z + unit n ν)) A) - Ad (u z) B) := by
      rw [Ad_sub, Ad_inv_Ad, ← Ad_mul, ← Ad_mul, Config.gauge]
      congr 2
      group
    rw [h₁]
    exact hback _
  have hWz (ν : Fin 4) (A : Mat) : ‖Ad (V.gauge u ν z) A - A‖ ≤ 4 * a * ‖A‖ := WilsonLoop.norm_Ad_sub_le_of_near ha₄ (hW ν z hzB) A
  have hC₃ : 0 ≤ C₂ * a := by positivity
  refine ⟨?_, fun ν hν ↦ ⟨fun hxν ↦ ?_, fun hxν Z' ↦ ?_⟩⟩
  · have hVn (κ : Fin 4) (b : Site n) : ‖(V κ b : Mat) - 1‖ ≤ 2 * η := by
      have h₁ : ‖Complex.I • X κ b‖ ≤ η := by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact ((norm_le_pi_norm (X κ) b).trans (norm_le_pi_norm X κ)).trans hX
      have h₂ := exp_small_bound (norm_nonneg (Complex.I • X κ b)) (h₁.trans (hηc.trans hcc₁))
      have h₃ := pow_le_pow_left₀ (norm_nonneg (Complex.I • X κ b)) h₁ 2
      have h₄ : V κ b = expU (Complex.I • X κ b) := by rw [hV, UX, moveC, oneC, mul_one]
      rw [h₄, expU_val]
      exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • X κ b)).trans (by linarith only [h₁, h₂, h₃, hηη])
    have h₁ := hlift hn₂ V y μ (fun κ b _ ↦ hVn κ b) (by linarith only [hη₀]) (by linarith only [hcc₃, hηc, mul_le_mul_of_nonneg_right hK₁ hc₀.le]) Z x hx
    rw [← hz, ← hB] at h₁
    have h₂ := norm_le_norm_add_norm_sub' B (((2 * h + 1 : ℕ) : ℂ) • Z)
    rw [hsmul] at h₂
    have h₃ : C₁ * (2 * η) * ‖Z‖ ≤ 2 * C₁ * η * (Lr h * ‖Z‖) := by
      have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg Z) hL₁) (by positivity : 0 ≤ 2 * C₁ * η)
      linarith only [this]
    have h₄ : 0 ≤ (4 * K + 2 * K * C₂) * η * (Lr h * ‖Z‖) := by positivity
    change _ ≤ (1 + _) * (Lr h * ‖Z‖)
    linarith only [h₁, h₂, h₃, h₄]
  · obtain ⟨x', hx'⟩ : ∃ x' : Pts h, offP h x' = offP h x + Pi.single ν 1 := offP_surj h fun σ ↦ by
      have h₁ := offP_inM h x σ
      rw [Pi.add_apply]
      by_cases hσ : σ = ν
      · rw [hσ] at h₁ ⊢
        rw [Pi.single_eq_same]
        omega
      · rw [Pi.single_eq_of_ne hσ, add_zero]
        exact h₁
    have hz' : z + unit n ν = ofs y (offP h x') := by rw [hx', ofs_add_single, one_smul, hz]
    have hq₁ := hface₀ Z x' (by rw [hx', Pi.add_apply, Pi.single_eq_of_ne hν.symm, add_zero, hx])
    rw [← hz'] at hq₁
    obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : Mat, Q₁ = Ad (u (z + unit n ν)) (faceLift V y μ h Z μ (z + unit n ν)) := ⟨_, rfl⟩
    refine (hstep ν _).trans ?_
    rw [← hQ₁] at hq₁ ⊢
    have h₁ : ‖Q₁‖ ≤ (Lr h + 1) * ‖Z‖ := by
      have h₂ := norm_le_norm_add_norm_sub' Q₁ (((2 * h + 1 : ℕ) : ℂ) • Z)
      rw [hsmul] at h₂
      have h₃ := mul_le_mul_of_nonneg_right ha₂ (norm_nonneg Z)
      linarith only [h₂, h₃, hq₁]
    have h₂ : ‖Ad (V.gauge u ν z) Q₁ - Ad (u z) B‖ ≤ C₂ * a * ‖Z‖ := by
      have h₃ := norm_sub_le_norm_sub_add_norm_sub (Ad (V.gauge u ν z) Q₁) Q₁ (Ad (u z) B)
      have h₄ := norm_sub_le_norm_sub_add_norm_sub Q₁ (((2 * h + 1 : ℕ) : ℂ) • Z) (Ad (u z) B)
      rw [norm_sub_rev (((2 * h + 1 : ℕ) : ℂ) • Z)] at h₄
      have h₅ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4 * a)
      have h₆ : 0 ≤ (4 * (Lr h + 1) + 320 * Lr h ^ 2) * a * ‖Z‖ := by positivity
      rw [hC₂]
      linarith only [h₃, h₄, h₅, h₆, hq₁, hq₂, hWz ν Q₁]
    have h₃ : (1 + 4 * (K * η)) * (C₂ * a * ‖Z‖) ≤ 2 * (C₂ * a * ‖Z‖) := mul_le_mul_of_nonneg_right (by linarith only [hKη]) (by positivity)
    have h₄ : 2 * (C₂ * a * ‖Z‖) = 2 * K * C₂ * (δ + η ^ 2) * ‖Z‖ := by rw [ha]; ring
    have h₅ : 0 ≤ (4 * K + 2 * C₁) * (δ + η ^ 2) * ‖Z‖ := by positivity
    have h₆ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1 + 4 * (K * η))
    linarith only [h₃, h₄, h₅, h₆]
  · obtain ⟨y', hy'⟩ : ∃ y' : Site n, y' = cPlus y ν h := ⟨_, rfl⟩
    rw [← hy']
    have hw (σ : Fin 4) : 0 ≤ (Pi.single ν ((2 * h + 1 : ℕ) : ℤ) : Fin 4 → ℤ) σ ∧ (Pi.single ν ((2 * h + 1 : ℕ) : ℤ) : Fin 4 → ℤ) σ ≤ 2 * h + 1 := by
      by_cases hσ : σ = ν
      · rw [hσ, Pi.single_eq_same]
        omega
      · rw [Pi.single_eq_of_ne hσ]
        omega
    have hwμ : (Pi.single ν ((2 * h + 1 : ℕ) : ℤ) : Fin 4 → ℤ) μ = 0 := Pi.single_eq_of_ne hν.symm _
    obtain ⟨x', hx'⟩ : ∃ x' : Pts h, offP h x' = offP h x + Pi.single ν (-(2 * h : ℤ)) := offP_surj h fun σ ↦ by
      have h₁ := offP_inM h x σ
      rw [Pi.add_apply]
      by_cases hσ : σ = ν
      · rw [hσ] at h₁ ⊢
        rw [Pi.single_eq_same]
        omega
      · rw [Pi.single_eq_of_ne hσ, add_zero]
        exact h₁
    have hz' : z + unit n ν = ofs y' (offP h x') := by
      rw [hy', cPlus, GridMaps.ofs_ofs, hx', add_left_comm, ← Pi.single_add, hz]
      have h₁ : ((2 * h + 1 : ℕ) : ℤ) + -(2 * h : ℤ) = 1 := by push_cast; ring
      rw [h₁, ofs_add_single, one_smul]
    obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁ : Mat, Z₁ = Ad (u y') Z' := ⟨_, rfl⟩
    have hq₁ := hface y' (Pi.single ν ((2 * h + 1 : ℕ) : ℤ)) hy' hw hwμ Z' x' (by rw [hx', Pi.add_apply, Pi.single_eq_of_ne hν.symm, add_zero, hx])
    have hy'B : InLiftBox y h y' := InLiftBox.of_block hn₂ hy' hw hwμ (.inl (by
      have := bm_ofs (h := h) (y := y') hn₂ (v := (0 : Fin 4 → ℤ)) fun σ ↦ by rw [Pi.zero_apply]; omega
      rwa [GridMaps.ofs_zero] at this))
    have hZ₁n : ‖Z₁‖ ≤ 2 * ‖Z'‖ := by
      have h₁ := WilsonLoop.norm_Ad_sub_le_of_near (by linarith only [hKη]) (hu y' hy'B).1 Z'
      have h₂ := norm_le_norm_add_norm_sub' (Ad (u y') Z') Z'
      have h₃ := mul_le_mul_of_nonneg_right hKη (norm_nonneg Z')
      rw [hZ₁]
      linarith only [h₁, h₂, h₃]
    obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : Mat, Q₁ = Ad (u (z + unit n ν)) (faceLift V y' μ h Z' μ (z + unit n ν)) := ⟨_, rfl⟩
    rw [← hz', ← hQ₁, ← hZ₁] at hq₁
    refine (hstep ν _).trans ?_
    rw [← hQ₁]
    have h₁ : ‖Q₁‖ ≤ (Lr h + 1) * ‖Z₁‖ := by
      have h₂ := norm_le_norm_add_norm_sub' Q₁ (((2 * h + 1 : ℕ) : ℂ) • Z₁)
      rw [hsmul] at h₂
      have h₃ := mul_le_mul_of_nonneg_right ha₂ (norm_nonneg Z₁)
      linarith only [h₂, h₃, hq₁]
    -- the average on the coarse bond, in the gauge
    have hM : ‖(avgM (V.gauge u) y ν h : Mat) - 1‖ ≤ 40 * (Lr h * a) := by
      classical
      obtain ⟨W', hW'⟩ : ∃ W' : Config N n, W' = fun κ b ↦ if BoxBond y h ν κ b then V.gauge u κ b else 1 := ⟨_, rfl⟩
      have h₂ : avgM (V.gauge u) y ν h = avgM W' y ν h := avgM_local hn₂ fun κ b hb hb' ↦ by rw [hW']; exact (ite_eq_left (show BoxBond y h ν κ b from ⟨hb, hb'⟩)).symm
      rw [h₂]
      refine (norm_avgM_sub_one_le y ν (V := W') (a := a) (fun κ b ↦ ?_) ha₃).2
      rw [hW']
      by_cases hb : BoxBond y h ν κ b
      · simp only [hb, ↓reduceIte]
        refine hW κ b ?_
        rcases hb.1 with hb | hb
        · exact InLiftBox.of_block (w := 0) (μ := μ) hn₂ (GridMaps.ofs_zero y).symm (fun σ ↦ ⟨le_rfl, by rw [Pi.zero_apply]; positivity⟩) rfl (.inl hb)
        · intro σ
          by_cases hσ : σ = ν
          · exact ((hb σ).2 hσ).2
          · have := ((hb σ).1 hσ).2
            omega
      · simp only [hb, ↓reduceIte, Units.val_one, sub_self, norm_zero]
        exact ha₀
    have hMZ : Ad (avgM V y ν h) Z' = Ad (avgM (V.gauge u) y ν h) Z₁ := by
      rw [avgM_gauge, ← hy', hu₁, one_mul, hZ₁, ← Ad_mul]
      congr 1
      group
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ‖Ad (avgM V y ν h) Z' - Z‖ := ⟨_, rfl⟩
    have h₂ : ‖Z₁ - Z‖ ≤ D + 320 * (Lr h * a) * ‖Z'‖ := by
      have h₃ := WilsonLoop.norm_Ad_sub_le_of_near (by linarith only [ha₃]) hM Z₁
      have h₄ := norm_sub_le_norm_sub_add_norm_sub Z₁ (Ad (avgM (V.gauge u) y ν h) Z₁) Z
      rw [← hMZ, ← hD] at h₄
      rw [← hMZ, norm_sub_rev] at h₃
      have h₅ := mul_le_mul_of_nonneg_left hZ₁n (by positivity : 0 ≤ 4 * (40 * (Lr h * a)))
      linarith only [h₃, h₄, h₅]
    have h₃ : ‖Ad (V.gauge u ν z) Q₁ - Ad (u z) B‖ ≤ Lr h * D + C₂ * a * (‖Z‖ + ‖Z'‖) := by
      have h₄ := norm_sub_le_norm_sub_add_norm_sub (Ad (V.gauge u ν z) Q₁) Q₁ (Ad (u z) B)
      have h₅ := norm_sub_le_norm_sub_add_norm_sub Q₁ (((2 * h + 1 : ℕ) : ℂ) • Z₁) (Ad (u z) B)
      have h₆ := norm_sub_le_norm_sub_add_norm_sub (((2 * h + 1 : ℕ) : ℂ) • Z₁) (((2 * h + 1 : ℕ) : ℂ) • Z) (Ad (u z) B)
      rw [← smul_sub, hsmul, norm_sub_rev (((2 * h + 1 : ℕ) : ℂ) • Z)] at h₆
      have h₇ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4 * a)
      have h₈ := mul_le_mul_of_nonneg_left hZ₁n (by positivity : 0 ≤ 4 * a * (Lr h + 1) + C₁ * a)
      have h₉ := mul_le_mul_of_nonneg_left h₂ hL.le
      have h₁₀ : 0 ≤ (8 * (Lr h + 1) + C₁ + 320 * Lr h ^ 2) * a * ‖Z‖ := by positivity
      rw [hC₂]
      linarith only [h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hq₁, hq₂, hWz ν Q₁]
    have hD₀ : 0 ≤ D := by rw [hD]; exact norm_nonneg _
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ‖Z‖ + ‖Z'‖ := ⟨_, rfl⟩
    have hs₀ : 0 ≤ s := by rw [hs]; positivity
    rw [← hs] at h₃ ⊢
    rw [← hD]
    change _ ≤ (1 + _) * (Lr h * D) + _
    have h₄ : 4 * (K * η) * (C₂ * a * s) ≤ 1 * (C₂ * a * s) := mul_le_mul_of_nonneg_right (by linarith only [hKη]) (by positivity)
    have h₅ : 2 * (C₂ * a * s) = 2 * K * C₂ * (δ + η ^ 2) * s := by rw [ha]; ring
    have h₆ : 0 ≤ (4 * K + 2 * C₁) * (δ + η ^ 2) * s := by positivity
    have h₇ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1 + 4 * (K * η))
    have h₈ : 0 ≤ (2 * C₁ + 2 * K * C₂) * η * (Lr h * D) := by positivity
    linarith only [h₄, h₅, h₆, h₇, h₈]

end RelativeAverage

end CoreLean

end

end
