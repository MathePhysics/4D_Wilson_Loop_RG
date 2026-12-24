module

public import CoreLean.RetainedUnitCircCone
public import CoreLean.SFCovarianceLoc1
public import CoreLean.SmallPlaquettes

@[expose] public section

/-! # `thm:unit-lattice`(i), step 4: the circulation at a plaquette near the identity

The circulation `∂_V B(p)` of a plaquette `p = p_{μν}(y)` reads `V` and `B` only on the four bonds of `p`
(`circV_congr_V`, `circV_cutP`). If `V = e^{iA'}` on these bonds with `‖A'‖ ≤ 1/512`, then
`‖∂B(p) − ∂_VB(p)‖ ≤ 8·128²‖A'‖M`, `M` a bound of `B` on the four bonds (`circV_near_one`, from `circ_compare` with
the trivial gauge). -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AverageHolo RelativeAverage

variable {N : ℕ} {n : ℕ} [NeZero n]

/-- The four bonds `(μ, y)`, `(ν, y + e_μ)`, `(μ, y + e_ν)`, `(ν, y)` of the plaquette `p_{μν}(y)`. -/
def PlaqBond (μ ν : Fin 4) (y : Site n) (ρ : Fin 4) (z : Site n) : Prop :=
  (ρ = μ ∧ z = y) ∨ (ρ = ν ∧ z = y + unit n μ) ∨ (ρ = μ ∧ z = y + unit n ν) ∨ (ρ = ν ∧ z = y)

lemma plaqBond_1 (μ ν : Fin 4) (y : Site n) : PlaqBond μ ν y μ y := Or.inl ⟨rfl, rfl⟩
lemma plaqBond_2 (μ ν : Fin 4) (y : Site n) : PlaqBond μ ν y ν (y + unit n μ) := Or.inr (Or.inl ⟨rfl, rfl⟩)
lemma plaqBond_3 (μ ν : Fin 4) (y : Site n) : PlaqBond μ ν y μ (y + unit n ν) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
lemma plaqBond_4 (μ ν : Fin 4) (y : Site n) : PlaqBond μ ν y ν y := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

open Classical in
/-- The restriction of a form to the four bonds of a plaquette. -/
def cutL (μ ν : Fin 4) (y : Site n) : Form1 N n →L[ℂ] Form1 N n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B ρ z => if PlaqBond μ ν y ρ z then B ρ z else 0
      map_add' := fun B B' => by funext ρ w; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c B => by funext ρ w; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }

lemma cutL_of {μ ν : Fin 4} {y : Site n} (B : Form1 N n) {ρ : Fin 4} {z : Site n} (h : PlaqBond μ ν y ρ z) :
    cutL μ ν y B ρ z = B ρ z := by
  classical
  show (if PlaqBond μ ν y ρ z then B ρ z else 0) = B ρ z
  rw [if_pos h]

lemma norm_cutL_le (μ ν : Fin 4) (y : Site n) (B : Form1 N n) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ ρ z, PlaqBond μ ν y ρ z → ‖B ρ z‖ ≤ M) : ‖cutL μ ν y B‖ ≤ M := by
  classical
  refine (pi_norm_le_iff_of_nonneg hM).2 fun ρ => (pi_norm_le_iff_of_nonneg hM).2 fun w => ?_
  show ‖(if PlaqBond μ ν y ρ w then B ρ w else 0)‖ ≤ M
  split_ifs with h
  · exact hB ρ w h
  · rw [norm_zero]; exact hM

lemma circ_cutL (μ ν : Fin 4) (y : Site n) (B : Form1 N n) : circ (cutL μ ν y B) μ ν y = circ B μ ν y := by
  simp only [circ, cutL_of B (plaqBond_1 μ ν y), cutL_of B (plaqBond_2 μ ν y), cutL_of B (plaqBond_3 μ ν y),
    cutL_of B (plaqBond_4 μ ν y)]

/-- The holonomy of a plaquette reads the four bonds. -/
lemma plaq_congr {μ ν : Fin 4} {y : Site n} {V V' : Config N n} (hV : ∀ ρ z, PlaqBond μ ν y ρ z → V ρ z = V' ρ z) :
    plaq V μ ν y = plaq V' μ ν y := by
  rw [plaq_eq, plaq_eq, hV μ y (plaqBond_1 μ ν y), hV ν _ (plaqBond_2 μ ν y), hV μ _ (plaqBond_3 μ ν y),
    hV ν y (plaqBond_4 μ ν y)]

lemma pFun_congr_V {μ ν : Fin 4} {y : Site n} {V V' : Config N n} (hV : ∀ ρ z, PlaqBond μ ν y ρ z → V ρ z = V' ρ z) :
    pFun V μ ν y = pFun V' μ ν y := by
  funext B
  unfold pFun
  rw [plaq_congr (V := moveC V B) (V' := moveC V' B) (fun ρ z h => by simp only [moveC, hV ρ z h]), plaq_congr hV]

lemma pFun_cutL (V : Config N n) (μ ν : Fin 4) (y : Site n) (B : Form1 N n) :
    pFun V μ ν y (cutL μ ν y B) = pFun V μ ν y B := by
  unfold pFun
  rw [plaq_congr (V := moveC V (cutL μ ν y B)) (V' := moveC V B) (fun ρ z h => by simp only [moveC, cutL_of B h])]

/-- **The circulation reads `V` on the four bonds.** -/
lemma circV_congr_V {μ ν : Fin 4} {y : Site n} {V V' : Config N n} (hV : ∀ ρ z, PlaqBond μ ν y ρ z → V ρ z = V' ρ z) :
    circV V μ ν y = circV V' μ ν y := by
  unfold circV
  rw [pFun_congr_V hV]

/-- **The circulation reads `B` on the four bonds.** -/
lemma circV_cutL (V : Config N n) (μ ν : Fin 4) (y : Site n) (B : Form1 N n) :
    circV V μ ν y B = circV V μ ν y (cutL μ ν y B) := by
  by_cases hd : DifferentiableAt ℂ (pFun V μ ν y) 0
  · have e : pFun V μ ν y = pFun V μ ν y ∘ cutL μ ν y := funext fun B => (pFun_cutL V μ ν y B).symm
    have hd' : DifferentiableAt ℂ (pFun V μ ν y) (cutL μ ν y 0) := by rw [map_zero]; exact hd
    have hc := hd'.hasFDerivAt.comp (0 : Form1 N n) (cutL μ ν y).hasFDerivAt
    rw [map_zero] at hc
    unfold circV
    conv_lhs => rw [e, hc.fderiv]
    rfl
  · unfold circV
    rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- **The circulation near the identity**: if `V = e^{iA'}` on the four bonds of `p_{μν}(y)` with
`‖A'‖ ≤ 1/512` and `‖B‖ ≤ M` on these bonds, then `‖∂B(p) − ∂_VB(p)‖ ≤ 8·128²‖A'‖M`. -/
theorem circV_near_one (V : Config N n) (μ ν : Fin 4) (y : Site n) (A' : Form1 N n) (hA : ‖A'‖ ≤ 1 / 512)
    (hV : ∀ ρ z, PlaqBond μ ν y ρ z → V ρ z = moveC (oneC (N := N)) A' ρ z) (B : Form1 N n) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ ρ z, PlaqBond μ ν y ρ z → ‖B ρ z‖ ≤ M) :
    ‖circ B μ ν y - circV V μ ν y B‖ ≤ 8 * 128 ^ 2 * ‖A'‖ * M := by
  rw [circV_congr_V hV, circV_cutL, ← circ_cutL μ ν y B]
  have hc := circ_compare (moveC (oneC (N := N)) A') (fun _ => 1) A' (P := fun _ => True)
    (fun ρ w _ _ => by simp [Config.gauge]) hA μ ν y trivial trivial trivial trivial (cutL μ ν y B)
  have e1 : AdF (fun _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (cutL μ ν y B) = cutL μ ν y B := by
    funext ρ z; simp [AdF]
  have e2 : restP (fun _ : Site n => True) (cutL μ ν y B) = cutL μ ν y B := by
    funext ρ z; exact restP_apply_of _ _ trivial trivial
  rw [e1, e2, Ad_one] at hc
  refine hc.trans ?_
  have h0 : 0 ≤ 8 * 128 ^ 2 * ‖A'‖ := by positivity
  exact mul_le_mul_of_nonneg_left (norm_cutL_le μ ν y B hM hB) h0

/-! ### One bond of `T^{(j)}`: the transport and the average at `U = e^{iX}` on its region -/

section Bond

open MultiscaleAverages AxialStraightLattice AxialReference SFLocality BoxGeometry RegularAverages

variable (h m k : ℕ)

/-- The integer coordinates of a site of `T^{(j)}`. -/
def cOf {j : ℕ} (y : Site (nn h m k j)) : Fin 4 → ℤ := fun σ => ((y σ).val : ℤ)

lemma baseOf_top (j : ℕ) (y : Site (nn h m k j)) : LevelsBridge.baseOf h m k (cOf h m k y) j j = y := by
  funext σ
  simp only [LevelsBridge.baseOf, cOf, Nat.sub_self, pow_zero, one_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

lemma img_zero' {j : ℕ} (b : Site (nn h m k j)) : img h b j 0 = b := by
  funext σ; simp [img, qt, ofs]


lemma rg_top0 (j : ℕ) (κ : Fin 4) : Rg h j κ j 0 := fun σ => by
  have : (0 : ℤ) ≤ if σ = κ ∨ σ = κ then Lz h ^ j else 0 := by
    split_ifs <;> [exact pow_nonneg (by unfold Lz; omega) _; exact le_rfl]
  simp only [Hw, sub_self, Int.zero_ediv, neg_zero, Pi.zero_apply]; exact ⟨le_rfl, by linarith⟩


lemma rg_top1 (j : ℕ) (κ : Fin 4) : Rg h j κ j (0 + Lz h ^ j • Pi.single κ 1) := fun σ => by
  simp only [Hw, sub_self, Int.zero_ediv, neg_zero, add_zero, zero_add, Pi.smul_apply, smul_eq_mul]
  by_cases hσ : σ = κ
  · subst hσ; simp; exact pow_nonneg (by unfold Lz; omega) _
  · simp [Pi.single_apply, hσ]


lemma rb_top (j : ℕ) (κ : Fin 4) : RB h j κ j 0 κ :=
  ⟨fun σ => dvd_zero _, rg_top0 h j κ, rg_top1 h j κ⟩

/-- The region hypothesis at one bond `(κ, y)` of `T^{(j)}`: `U = e^{iX}` on the bonds of the region, with
`‖X‖ ≤ t'L^{-j}` there. -/
def RegionExpX (j : ℕ) (U : Config N (nn h m k 0)) (X : Form1 N (nn h m k 0)) (t' : ℝ) (κ : Fin 4)
    (y : Site (nn h m k j)) : Prop :=
  ∀ ρ x', Lat (Lz h) 0 x' → Rg h j κ 0 x' → Rg h j κ 0 (x' + Lz h ^ 0 • Pi.single ρ 1) →
    U ρ (img h (LevelsBridge.baseOf h m k (cOf h m k y) j 0) 0 x') =
        moveC (oneC (N := N)) X ρ (img h (LevelsBridge.baseOf h m k (cOf h m k y) j 0) 0 x') ∧
      ‖X ρ (img h (LevelsBridge.baseOf h m k (cOf h m k y) j 0) 0 x')‖ ≤ t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ j)⁻¹

lemma cone_of_regionExpX {j : ℕ} (hjk : j ≤ k) (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) {U : Config N (nn h m k 0)}
    {X : Form1 N (nn h m k 0)} {t' : ℝ} {κ : Fin 4} {y : Site (nn h m k j)} (hR : RegionExpX h m k j U X t' κ y) :
    ConeB h m k (fun μ z => U μ z = moveC (oneC (N := N)) X μ z) j κ y := by
  have := coneB_of_region h m k j hjk hn κ (cOf h m k y) (fun μ z => U μ z = moveC (oneC (N := N)) X μ z)
    (fun ρ x' hx h1 h2 => (hR ρ x' hx h1 h2).1)
  rwa [baseOf_top] at this

/-- **The transport of a bond of `T^{(j)}`**: under the region hypothesis, `M^j(U)(κ, y) = e^{iA'}` with
`‖A'‖ ≤ K_ot'` (`coneB_of_region`, `Mpow_local`, `levels_expX`). -/
theorem bond_expX (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hh : 1 ≤ h) :
    ∃ c Ko : ℝ, 0 < c ∧ 0 ≤ Ko ∧ ∀ (m k j : ℕ), j ≤ k → (∀ l, 4 * h + 4 ≤ nn h m k l) →
      ∀ (U : Config N (nn h m k 0)) (X : Form1 N (nn h m k 0)) (t' : ℝ) (κ : Fin 4) (y : Site (nn h m k j)),
      RegionExpX h m k j U X t' κ y → 0 ≤ t' → t' ≤ c →
      ∃ A' : Matrix (Fin N) (Fin N) ℂ,
        Mpow h m k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U j κ y = expU (Complex.I • A') ∧
          ‖A'‖ ≤ Ko * t' := by
  obtain ⟨c, Ko, hc, hKo, hlev⟩ := LevelsBridge.levels_expX h G hGc hN hh
  refine ⟨c, Ko, hc, hKo, ?_⟩
  intro m k j hjk hn U X t' κ y hR ht0 htc
  obtain ⟨A', hA, hAn⟩ := hlev m k j κ hjk hn (cOf h m k y) X t' (fun ρ x hx h1 h2 => (hR ρ x hx h1 h2).2) ht0 htc
    j le_rfl κ 0 (fun σ => dvd_zero _) (rg_top0 h j κ) (rg_top1 h j κ)
  rw [img_zero', baseOf_top] at hA
  refine ⟨A', ?_, by simpa using hAn⟩
  rw [Mpow_local hn U (moveC oneC X) j κ y (cone_of_regionExpX h m k hjk hn hR), hA]

/-- The factor of `qcomp_diff`: `(e^{Σ_l 8L³CK_ot'L^{-(j-l)}} − 1)R ≤ 2·8L³CK_ot'R` if `8L³CK_ot' ≤ 1`. -/
lemma exp_part_le {Lr C Ko t' : ℝ} (hL3 : 3 ≤ Lr) (hC : 0 ≤ C) (hKo : 0 ≤ Ko) (ht0 : 0 ≤ t')
    (hKt : 8 * Lr ^ 3 * C * Ko * t' ≤ 1) (j : ℕ) {R : ℝ} (hR0 : 0 ≤ R) :
    (Real.exp (∑ l ∈ Finset.range j, 8 * Lr ^ 3 * C * (Ko * t' * (Lr ^ (j - l))⁻¹)) - 1) * R ≤
      2 * (8 * Lr ^ 3 * C * Ko) * t' * R := by
  have hL0 : 0 < Lr := by linarith
  have hs0 : 0 ≤ ∑ l ∈ Finset.range j, 8 * Lr ^ 3 * C * (Ko * t' * (Lr ^ (j - l))⁻¹) :=
    Finset.sum_nonneg fun l _ => by positivity
  have hs : ∑ l ∈ Finset.range j, 8 * Lr ^ 3 * C * (Ko * t' * (Lr ^ (j - l))⁻¹) ≤
      8 * Lr ^ 3 * C * Ko * t' / 2 := by
    have hg := RelativeAverage.geom_partial hL3 j j le_rfl
    simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hg
    calc ∑ l ∈ Finset.range j, 8 * Lr ^ 3 * C * (Ko * t' * (Lr ^ (j - l))⁻¹) =
          8 * Lr ^ 3 * C * Ko * t' * ∑ l ∈ Finset.range j, (Lr ^ (j - l))⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ 8 * Lr ^ 3 * C * Ko * t' * (1 / 2) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 8 * Lr ^ 3 * C * Ko * t' / 2 := by ring
  set s := ∑ l ∈ Finset.range j, 8 * Lr ^ 3 * C * (Ko * t' * (Lr ^ (j - l))⁻¹)
  have he : Real.exp s - 1 ≤ 2 * (8 * Lr ^ 3 * C * Ko) * t' := by
    have h1 : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; linarith
    have h2 := Real.abs_exp_sub_one_le h1
    rw [abs_of_nonneg hs0] at h2
    calc Real.exp s - 1 ≤ |Real.exp s - 1| := le_abs_self _
      _ ≤ 2 * s := h2
      _ ≤ 2 * (8 * Lr ^ 3 * C * Ko) * t' := by linarith
  exact mul_le_mul_of_nonneg_right he hR0

/-- **The average at a bond of `T^{(j)}`**: under the region hypothesis,
`‖Lʲ(Q_j(U) − Q_j(id))B(κ, y)‖ ≤ C_qt'L^{-3j}Σ_{region}‖B‖` (`coneB_of_region`, `Qcomp_local`, `qcomp_diff`). -/
theorem bond_qdiff (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hh : 1 ≤ h) :
    ∃ c Cq : ℝ, 0 < c ∧ 0 ≤ Cq ∧ ∀ (m k j : ℕ), j ≤ k → (∀ l, 4 * h + 4 ≤ nn h m k l) →
      ∀ (U : Config N (nn h m k 0)) (X B : Form1 N (nn h m k 0)) (t' : ℝ) (κ : Fin 4) (y : Site (nn h m k j)),
      RegionExpX h m k j U X t' κ y → 0 ≤ t' → t' ≤ c →
      ‖(((2 * h + 1 : ℕ) : ℂ)) ^ j •
          (Qcomp h m k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U j B κ y -
            Qcomp h m k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) oneC j B κ y)‖ ≤
        Cq * t' * ((((((2 * h + 1 : ℕ) : ℝ)) ^ 3)⁻¹) ^ j *
          ell1 h j κ 0 (fun x ν => ‖B ν (img h (LevelsBridge.baseOf h m k (cOf h m k y) j 0) 0 x)‖)) := by
  obtain ⟨c, Ko, C, hc, hKo, hC, hdiff⟩ := LevelsBridge.qcomp_diff h G hGc hN hh
  have hL3 : (3 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by
    push_cast; have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hK : 0 ≤ 8 * ((2 * h + 1 : ℕ) : ℝ) ^ 3 * C * Ko := by positivity
  refine ⟨min (min c (c / (Ko + 1))) (1 / (8 * ((2 * h + 1 : ℕ) : ℝ) ^ 3 * C * Ko + 1)),
    2 * (8 * ((2 * h + 1 : ℕ) : ℝ) ^ 3 * C * Ko), ?_, by positivity, ?_⟩
  · refine lt_min (lt_min hc (div_pos hc (by linarith))) (by positivity)
  intro m k j hjk hn U X B t' κ y hR ht0 htc
  have htc1 : t' ≤ c := htc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKoc : Ko * t' ≤ c := by
    have h1 : t' ≤ c / (Ko + 1) := htc.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : t' * (Ko + 1) ≤ c := by rwa [le_div_iff₀ (by linarith)] at h1
    nlinarith
  have hKt : 8 * ((2 * h + 1 : ℕ) : ℝ) ^ 3 * C * Ko * t' ≤ 1 := by
    have h1 : t' ≤ 1 / (8 * ((2 * h + 1 : ℕ) : ℝ) ^ 3 * C * Ko + 1) := htc.trans (min_le_right _ _)
    have h2 : t' * (8 * ((2 * h + 1 : ℕ) : ℝ) ^ 3 * C * Ko + 1) ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at h1
    nlinarith
  have hd := hdiff m k j κ hjk hn (cOf h m k y) X B t' (fun ρ x hx h1 h2 => (hR ρ x hx h1 h2).2) ht0 htc1 hKoc
  have hle := le_ell1 (f := fun x ν => ‖(((((2 * h + 1 : ℕ) : ℂ)) ^ j) •
          (Qcomp h m k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (moveC oneC X) j B -
            Qcomp h m k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) oneC j B)) ν
              (img h (LevelsBridge.baseOf h m k (cOf h m k y) j j) j x)‖) (fun _ _ => norm_nonneg _) (rb_top h j κ)
  have hR0 : 0 ≤ ((((((2 * h + 1 : ℕ) : ℝ)) ^ 3)⁻¹) ^ j *
      ell1 h j κ 0 (fun x ν => ‖B ν (img h (LevelsBridge.baseOf h m k (cOf h m k y) j 0) 0 x)‖)) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun ν _ => ?_)
    split_ifs; exacts [norm_nonneg _, le_rfl]
  have he := exp_part_le hL3 hC hKo ht0 hKt j hR0
  have ei : img h (LevelsBridge.baseOf h m k (cOf h m k y) j j) j 0 = y := by rw [img_zero', baseOf_top]
  rw [Qcomp_local hn U (moveC oneC X) B j κ y (cone_of_regionExpX h m k hjk hn hR)]
  refine le_trans (le_of_eq ?_) (hle.trans (hd.trans he))
  rw [ei]
  rfl

/-- **The flat average at a bond of `T^{(j)}`**: `‖LʲQ_j(id)B(κ, y)‖ ≤ 2L^{-3j}Σ_{region}‖B‖`
(`average_kernels_i` with `U = V = id`, `A' = 0`). -/
theorem bond_flat (hh : 1 ≤ h) (j : ℕ) (hjk : j ≤ k) (hn : ∀ l, 4 * h + 4 ≤ nn h m k l)
    (B : Form1 N (nn h m k 0)) (κ : Fin 4) (y : Site (nn h m k j)) :
    ‖(((2 * h + 1 : ℕ) : ℂ)) ^ j •
        Qcomp h m k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) oneC j B κ y‖ ≤
      2 * ((((((2 * h + 1 : ℕ) : ℝ)) ^ 3)⁻¹) ^ j *
        ell1 h j κ 0 (fun x ν => ‖B ν (img h (LevelsBridge.baseOf h m k (cOf h m k y) j 0) 0 x)‖)) := by
  obtain ⟨c, C, hc, hC, hk⟩ := RelativeAverage.average_kernels_i (N := N) h hh
  set base := LevelsBridge.baseOf h m k (cOf h m k y) j
  have hup : ∀ l, l < j → ∀ x, Lat (Lz h) (l + 1) x →
      up h m k l (img h (base (l + 1)) (l + 1) x) = img h (base l) l x := fun l hl x hx =>
    LevelsBridge.up_img h m k base l (lt_of_lt_of_le hl hjk)
      (LevelsBridge.base_up h m k (cOf h m k y) j l hl (lt_of_lt_of_le hl hjk)) x hx
  have hb := hk j κ (nn h m k) hn base (fun _ => oneC) (fun _ => oneC) (fun _ => 0)
    (fun l => (((2 * h + 1 : ℕ) : ℂ)) ^ l •
      Qcomp h m k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) oneC l B)
    (fun _ => 0) (fun _ => 0) 0 (fun _ => LevelsBridge.oneC_gauge)
    (fun l _ ν x _ _ _ => by simp [moveC, oneC])
    (fun l hl ρ x hx q0 q1 => ⟨fun μ' ν' z _ => by simp [LevelsBridge.plaq_oneC, CoreLean.SupportCont.hs_zero],
      fun ν z _ => by simp⟩)
    (fun l _ => ⟨le_rfl, le_rfl, by simp⟩) le_rfl hc.le (by simp)
    (fun l hl ρ x hx _ _ => by
      simp only [Pi.smul_apply, LevelsBridge.qcomp_succ_apply, LevelsBridge.mpow_oneC, hup l hl x hx, map_smul,
        smul_smul, pow_succ]
      ring_nf)
  have hle := le_ell1 (f := fun x ν => ‖((((2 * h + 1 : ℕ) : ℂ)) ^ j •
      Qcomp h m k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) oneC j B) ν
        (img h (base j) j x)‖) (fun _ _ => norm_nonneg _) (rb_top h j κ)
  have ei : img h (base j) j 0 = y := (img_zero' h m k _).trans (baseOf_top h m k j y)
  refine le_trans (le_of_eq ?_) (hle.trans (hb.trans (le_of_eq ?_)))
  · rw [ei]; rfl
  · simp only [pow_zero, one_smul, Qcomp_zero, LinearMap.id_apply]
    ring

end Bond

/-! ### One plaquette of `T^{(j)}` -/

lemma cutL_of_not {μ ν : Fin 4} {y : Site n} (B : Form1 N n) {ρ : Fin 4} {z : Site n} (h : ¬PlaqBond μ ν y ρ z) :
    cutL μ ν y B ρ z = 0 := by
  classical
  show (if PlaqBond μ ν y ρ z then B ρ z else 0) = 0
  rw [if_neg h]

lemma circV_congr_B (V : Config N n) {μ ν : Fin 4} {y : Site n} {B1 B2 : Form1 N n}
    (hB : ∀ ρ z, PlaqBond μ ν y ρ z → B1 ρ z = B2 ρ z) : circV V μ ν y B1 = circV V μ ν y B2 := by
  rw [circV_cutL V μ ν y B1, circV_cutL V μ ν y B2]
  congr 1
  funext ρ z
  by_cases hb : PlaqBond μ ν y ρ z
  · rw [cutL_of B1 hb, cutL_of B2 hb, hB ρ z hb]
  · rw [cutL_of_not B1 hb, cutL_of_not B2 hb]

lemma circ_sub' (B1 B2 : Form1 N n) (μ ν : Fin 4) (y : Site n) :
    circ (B1 - B2) μ ν y = circ B1 μ ν y - circ B2 μ ν y := by
  simp only [circ, Pi.sub_apply]; abel

lemma norm_circ_le' (B : Form1 N n) (μ ν : Fin 4) (y : Site n) :
    ‖circ B μ ν y‖ ≤ ‖B μ y‖ + ‖B ν (y + unit n μ)‖ + ‖B μ (y + unit n ν)‖ + ‖B ν y‖ := by
  unfold circ
  refine (norm_sub_le _ _).trans ?_
  have := norm_sub_le (B μ y + B ν (y + unit n μ)) (B μ (y + unit n ν))
  have := norm_add_le (B μ y) (B ν (y + unit n μ))
  linarith

lemma le_plaq4 {f : Fin 4 → Site n → ℝ} (hf : ∀ κ z, 0 ≤ f κ z) {μ ν : Fin 4} {y : Site n} {κ : Fin 4} {z : Site n}
    (hb : PlaqBond μ ν y κ z) : f κ z ≤ f μ y + f ν (y + unit n μ) + f μ (y + unit n ν) + f ν y := by
  have h1 := hf μ y
  have h2 := hf ν (y + unit n μ)
  have h3 := hf μ (y + unit n ν)
  have h4 := hf ν y
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

section Plaq

open MultiscaleAverages AxialStraightLattice AxialReference SFLocality BoxGeometry RegularAverages SFCov

variable (h m k : ℕ)

/-- `LʲQ_j(U)B`, the average of `B` on the bonds of `T^{(j)}` in the units of `T^{(j)}`. -/
def Bq (U : Config N (nn h m k 0)) (j : ℕ) (B : Form1 N (nn h m k 0)) : Form1 N (nn h m k j) :=
  (((2 * h + 1 : ℕ) : ℂ)) ^ j • Qcomp h m k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U j B

/-- `M^j(U)`, the transports of `T^{(j)}`. -/
def Vq (U : Config N (nn h m k 0)) (j : ℕ) : Config N (nn h m k j) :=
  Mpow h m k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U j

/-- The `ℓ¹`-sum of `B` over the bonds of `T^{(0)}` of the region of the bond `(κ, y)` of `T^{(j)}`. -/
def ellB (j : ℕ) (B : Form1 N (nn h m k 0)) (κ : Fin 4) (y : Site (nn h m k j)) : ℝ :=
  ell1 h j κ 0 (fun x ν => ‖B ν (img h (LevelsBridge.baseOf h m k (cOf h m k y) j 0) 0 x)‖)

lemma ellB_nonneg (j : ℕ) (B : Form1 N (nn h m k 0)) (κ : Fin 4) (y : Site (nn h m k j)) : 0 ≤ ellB h m k j B κ y :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun ν _ => by split_ifs; exacts [norm_nonneg _, le_rfl]

lemma ellB_AdF1 (G : GaugeGroup N) {w : Site (nn h m k 0) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier)
    (j : ℕ) (A : Form1 N (nn h m k 0)) (κ : Fin 4) (y : Site (nn h m k j)) :
    ellB h m k j (AdF1 w A) κ y = ellB h m k j A κ y := by
  unfold ellB
  congr 1
  funext x ν
  simp only [AdF1, SmallPlaquettes.norm_Ad_unitary G (hw _)]

/-- **The circulation at a plaquette of `T^{(j)}`** (`eq:unit-circulations`, (4b)–(4d)): if `U^w = e^{iX}` on the
regions of the four bonds of `p = p_{μν}(y)` with `‖X‖ ≤ t'L^{-j}`, `w` with values in `G`, and the cone conditions
`QGood1` hold at the four bonds, then
`‖∂_{M^j(U)}(LʲQ_j(U)A)(p) − Ad_{w(Lʲy)}⁻¹∂(LʲQ_j(id)Ad_wA)(p)‖ ≤ Kt'L^{-3j}Σ_{b ∈ ∂p}ℓ¹_{region(b)}(A)`. -/
theorem plaq_compare (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hh : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (m k j : ℕ), j ≤ k → (∀ l, 4 * h + 4 ≤ nn h m k l) →
      ∀ (U : Config N (nn h m k 0)) (w : Site (nn h m k 0) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (A X : Form1 N (nn h m k 0)) (t' : ℝ) (μ ν : Fin 4) (y : Site (nn h m k j)),
      (∀ x, w x ∈ G.carrier) →
      (∀ κ z, PlaqBond μ ν y κ z → RegionExpX h m k j (U.gauge w) X t' κ z ∧ QGood1 h m k U j κ z) →
      0 ≤ t' → t' ≤ c →
      ‖circV (Vq h m k U j) μ ν y (Bq h m k U j A) -
          Ad (w (ups h m k j y))⁻¹ (circ (Bq h m k oneC j (AdF1 w A)) μ ν y)‖ ≤
        K * t' * ((((((2 * h + 1 : ℕ) : ℝ)) ^ 3)⁻¹) ^ j *
          (ellB h m k j A μ y + ellB h m k j A ν (y + unit _ μ) + ellB h m k j A μ (y + unit _ ν) +
            ellB h m k j A ν y)) := by
  obtain ⟨c1, Ko, hc1, hKo, hE⟩ := bond_expX h G hGc hN hh
  obtain ⟨c2, Cq, hc2, hCq, hQ⟩ := bond_qdiff h G hGc hN hh
  refine ⟨min (min c1 c2) (min 1 (1 / (512 * (Ko + 1)))), 8 * 128 ^ 2 * Ko * (2 + Cq) + Cq,
    lt_min (lt_min hc1 hc2) (lt_min one_pos (by positivity)), by positivity, ?_⟩
  intro m k j hjk hn U w A X t' μ ν y hw hyp ht0 htc
  have htc1 : t' ≤ c1 := htc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htc2 : t' ≤ c2 := htc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht1 : t' ≤ 1 := htc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKot : Ko * t' ≤ 1 / 512 := by
    have h1 : t' ≤ 1 / (512 * (Ko + 1)) := htc.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : t' * (512 * (Ko + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set P : ℝ := ((((((2 * h + 1 : ℕ) : ℝ)) ^ 3)⁻¹) ^ j) with hP
  have hP0 : 0 ≤ P := by positivity
  set S : ℝ := ellB h m k j A μ y + ellB h m k j A ν (y + unit _ μ) + ellB h m k j A μ (y + unit _ ν) +
    ellB h m k j A ν y with hS
  have hS0 : 0 ≤ S := by
    have e := ellB_nonneg h m k j A
    have e1 := e μ y; have e2 := e ν (y + unit _ μ); have e3 := e μ (y + unit _ ν); have e4 := e ν y
    simp only [hS]; linarith
  have hu1 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (w x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SmallPlaquettes.norm_Ad_unitary G (hw x)]; linarith [norm_nonneg Z]
  set u : Site (nn h m k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ := w ∘ ups h m k j with hu
  -- (a) the covariance of the circulation and of the transports
  have hcov : circV (Vq h m k U j) μ ν y (Bq h m k U j A) =
      Ad (u y)⁻¹ (circV (Vq h m k (U.gauge w) j) μ ν y (AdF u (Bq h m k U j A))) := by
    have e := circV_cov (Vq h m k U j) u μ ν y (Bq h m k U j A)
    have eg : (Vq h m k U j).gauge u = Vq h m k (U.gauge w) j := (Mpow_gauge h m k U w j hjk).symm
    rw [eg] at e
    rw [e, Ad_inv_Ad]
  -- (b) the covariance of the averages at the four bonds
  have hB : ∀ κ z, PlaqBond μ ν y κ z → AdF u (Bq h m k U j A) κ z = Bq h m k (U.gauge w) j (AdF1 w A) κ z := by
    intro κ z hb
    simp only [AdF, Bq, Pi.smul_apply]
    rw [Ad_smul, Qcomp_gauge_at1 h m k hn U w hu1 A j hjk κ z (hyp κ z hb).2]
    rfl
  rw [hcov, circV_congr_B _ hB]
  -- (c) the transports at the four bonds
  have hex : ∀ κ z, PlaqBond μ ν y κ z → ∃ A1 : Matrix (Fin N) (Fin N) ℂ,
      Vq h m k (U.gauge w) j κ z = expU (Complex.I • A1) ∧ ‖A1‖ ≤ Ko * t' := fun κ z hb =>
    hE m k j hjk hn (U.gauge w) X t' κ z (hyp κ z hb).1 ht0 htc1
  classical
  set A' : Form1 N (nn h m k j) := fun κ z => if hb : PlaqBond μ ν y κ z then (hex κ z hb).choose else 0 with hA'
  have hA'n : ‖A'‖ ≤ Ko * t' := by
    have h0 : 0 ≤ Ko * t' := mul_nonneg hKo ht0
    refine (pi_norm_le_iff_of_nonneg h0).2 fun κ => (pi_norm_le_iff_of_nonneg h0).2 fun z => ?_
    simp only [hA']
    split_ifs with hb
    · exact (hex κ z hb).choose_spec.2
    · rw [norm_zero]; exact h0
  have hA'V : ∀ κ z, PlaqBond μ ν y κ z → Vq h m k (U.gauge w) j κ z = moveC (oneC (N := N)) A' κ z := by
    intro κ z hb
    rw [(hex κ z hb).choose_spec.1]
    simp only [moveC, hA', dif_pos hb]
    simp [oneC]
  -- (d) the bounds at the four bonds
  have hdiff : ∀ κ z, PlaqBond μ ν y κ z →
      ‖Bq h m k (U.gauge w) j (AdF1 w A) κ z - Bq h m k oneC j (AdF1 w A) κ z‖ ≤ Cq * t' * (P * ellB h m k j A κ z) := by
    intro κ z hb
    have := hQ m k j hjk hn (U.gauge w) X (AdF1 w A) t' κ z (hyp κ z hb).1 ht0 htc2
    rw [← ellB_AdF1 h m k G hw j A κ z]
    simp only [Bq, Pi.smul_apply, ← smul_sub]
    exact this
  have hflat : ∀ κ z, ‖Bq h m k oneC j (AdF1 w A) κ z‖ ≤ 2 * (P * ellB h m k j A κ z) := by
    intro κ z
    rw [← ellB_AdF1 h m k G hw j A κ z]
    exact bond_flat h m k hh j hjk hn (AdF1 w A) κ z
  have hbig : ∀ κ z, PlaqBond μ ν y κ z → ‖Bq h m k (U.gauge w) j (AdF1 w A) κ z‖ ≤ (2 + Cq) * P * S := by
    intro κ z hb
    have h1 := hdiff κ z hb
    have h2 := hflat κ z
    have h3 : ellB h m k j A κ z ≤ S := le_plaq4 (f := fun κ z => ellB h m k j A κ z) (ellB_nonneg h m k j A) hb
    have h4 : ‖Bq h m k (U.gauge w) j (AdF1 w A) κ z‖ ≤
        ‖Bq h m k (U.gauge w) j (AdF1 w A) κ z - Bq h m k oneC j (AdF1 w A) κ z‖ +
          ‖Bq h m k oneC j (AdF1 w A) κ z‖ := norm_le_norm_sub_add _ _
    have h5 : P * ellB h m k j A κ z ≤ P * S := mul_le_mul_of_nonneg_left h3 hP0
    have h6 : Cq * t' * (P * ellB h m k j A κ z) ≤ Cq * (P * S) := by
      have : Cq * t' ≤ Cq := by nlinarith
      calc Cq * t' * (P * ellB h m k j A κ z) ≤ Cq * (P * ellB h m k j A κ z) :=
            mul_le_mul_of_nonneg_right this (mul_nonneg hP0 (ellB_nonneg h m k j A κ z))
        _ ≤ Cq * (P * S) := mul_le_mul_of_nonneg_left h5 hCq
    nlinarith
  -- (e) the two comparisons
  have hnear := circV_near_one (Vq h m k (U.gauge w) j) μ ν y A' (hA'n.trans hKot) hA'V
    (Bq h m k (U.gauge w) j (AdF1 w A)) (by positivity) hbig
  have hcirc : ‖circ (Bq h m k (U.gauge w) j (AdF1 w A)) μ ν y - circ (Bq h m k oneC j (AdF1 w A)) μ ν y‖ ≤
      Cq * t' * (P * S) := by
    rw [← circ_sub']
    refine (norm_circ_le' _ μ ν y).trans ?_
    simp only [Pi.sub_apply]
    have e1 := hdiff μ y (plaqBond_1 μ ν y)
    have e2 := hdiff ν (y + unit _ μ) (plaqBond_2 μ ν y)
    have e3 := hdiff μ (y + unit _ ν) (plaqBond_3 μ ν y)
    have e4 := hdiff ν y (plaqBond_4 μ ν y)
    have : Cq * t' * (P * S) = Cq * t' * (P * ellB h m k j A μ y) + Cq * t' * (P * ellB h m k j A ν (y + unit _ μ)) +
        Cq * t' * (P * ellB h m k j A μ (y + unit _ ν)) + Cq * t' * (P * ellB h m k j A ν y) := by
      simp only [hS]; ring
    rw [this]
    linarith
  -- (f) the sum
  have hinv : (u y)⁻¹ ∈ G.carrier := G.carrier.inv_mem (hw _)
  rw [show u y = w (ups h m k j y) from rfl] at hinv ⊢
  rw [← Ad_sub, SmallPlaquettes.norm_Ad_unitary G hinv]
  have htri : ‖circV (Vq h m k (U.gauge w) j) μ ν y (Bq h m k (U.gauge w) j (AdF1 w A)) -
        circ (Bq h m k oneC j (AdF1 w A)) μ ν y‖ ≤
      ‖circ (Bq h m k (U.gauge w) j (AdF1 w A)) μ ν y -
          circV (Vq h m k (U.gauge w) j) μ ν y (Bq h m k (U.gauge w) j (AdF1 w A))‖ +
        ‖circ (Bq h m k (U.gauge w) j (AdF1 w A)) μ ν y - circ (Bq h m k oneC j (AdF1 w A)) μ ν y‖ := by
    rw [norm_sub_rev (circ _ μ ν y) (circV _ μ ν y _)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hA'b : 8 * 128 ^ 2 * ‖A'‖ * ((2 + Cq) * P * S) ≤ 8 * 128 ^ 2 * (Ko * t') * ((2 + Cq) * P * S) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA'n (by norm_num)) (by positivity)
  have : (8 * 128 ^ 2 * Ko * (2 + Cq) + Cq) * t' * P * S =
      8 * 128 ^ 2 * (Ko * t') * ((2 + Cq) * P * S) + Cq * t' * (P * S) := by ring
  calc _ ≤ _ := htri
    _ ≤ 8 * 128 ^ 2 * (Ko * t') * ((2 + Cq) * P * S) + Cq * t' * (P * S) := by linarith
    _ = (8 * 128 ^ 2 * Ko * (2 + Cq) + Cq) * t' * P * S := this.symm
    _ = (8 * 128 ^ 2 * Ko * (2 + Cq) + Cq) * t' * (P * S) := by ring

end Plaq

end RetainedUnit
end CoreLean
