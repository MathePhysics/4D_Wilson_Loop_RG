module

public import CoreLean.RetainedUnitBondBounds

@[expose] public section

/-!
# Locality and covariance of the average on the unit lattice at one bond

The first two steps of the proof of `lem:unit-average-bond` of BALABAN_CORE.tex (`caba3218c234`).

* Locality (`lem:average`(ii)): `unitLog V B` depends only on `V` and `B` on the bonds of `B¹(c)`
  (`unitLog_congr`, `unitLog_restrict`, `Gfun_restrict`).
* Covariance (`eq:unit-average-gauge`): if `V^u = e^{iA}` on the bonds of `B¹(c)` with `u(c₋) = id`, then
  `F(V; B) = G(A, B^u)` with `B^u(b) = Ad_{u(b₋)}B(b)` (`unitLog_reduce`); for `u` with values in `G` on `B¹(c)` the
  map `B ↦ B^u` preserves `‖·‖_c` (`normC_AdF`).
* The central bond is a bond of `B¹(c)`, and `‖δ_{b₀}Z‖_c = ‖Z‖` (`normC_deltaB_bZero`).
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n] {h : ℕ}

/-! ### Norms on the bonds of `B¹(c)` -/

lemma restrictC_of_bond {y : Site n} {μ ν : Fin 4} {z : Site n} (hb : BondBc y h μ ν z) (Y : Form1 N n) :
    restrictC y h μ Y ν z = Y ν z := by
  classical
  simp [restrictC, hb]

lemma restrictC_of_not_bond {y : Site n} {μ ν : Fin 4} {z : Site n} (hb : ¬ BondBc y h μ ν z) (Y : Form1 N n) :
    restrictC y h μ Y ν z = 0 := by
  classical
  simp [restrictC, hb]

lemma restrictC_restrictC (y : Site n) (μ : Fin 4) (Y : Form1 N n) :
    restrictC y h μ (restrictC y h μ Y) = restrictC y h μ Y := by
  funext ν z
  by_cases hb : BondBc y h μ ν z
  · rw [restrictC_of_bond hb, restrictC_of_bond hb]
  · rw [restrictC_of_not_bond hb, restrictC_of_not_bond hb]

lemma normC_restrictC (y : Site n) (μ : Fin 4) (Y : Form1 N n) :
    normC y h μ (restrictC y h μ Y) = normC y h μ Y := by
  simp only [normC, restrictC_restrictC]

lemma normC_le_norm (y : Site n) (μ : Fin 4) (Y : Form1 N n) : normC y h μ Y ≤ ‖Y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ν => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    fun z => ?_
  by_cases hb : BondBc y h μ ν z
  · rw [restrictC_of_bond hb]; exact (norm_le_pi_norm (Y ν) z).trans (norm_le_pi_norm Y ν)
  · rw [restrictC_of_not_bond hb, norm_zero]; exact norm_nonneg _

lemma norm_val_le_normC {y : Site n} {μ ν : Fin 4} {z : Site n} (hb : BondBc y h μ ν z) (Y : Form1 N n) :
    ‖Y ν z‖ ≤ normC y h μ Y := by
  rw [← restrictC_of_bond hb Y]
  exact (norm_le_pi_norm (restrictC y h μ Y ν) z).trans (norm_le_pi_norm (restrictC y h μ Y) ν)

lemma normC_sub (y : Site n) (μ : Fin 4) (Y Y' : Form1 N n) :
    normC y h μ (Y - Y') = ‖restrictC y h μ Y - restrictC y h μ Y'‖ := by
  rw [normC, ← restrictCL_apply, map_sub]; rfl

lemma normC_smul (y : Site n) (μ : Fin 4) (t : ℂ) (Y : Form1 N n) :
    normC y h μ (t • Y) = ‖t‖ * normC y h μ Y := by
  rw [normC, ← restrictCL_apply, map_smul, norm_smul]; rfl

/-- `B ↦ B^u` preserves `‖·‖_c` when `u` has values in `G` on `B¹(c)`. -/
lemma normC_AdF {G : GaugeGroup N} {y : Site n} {μ : Fin 4} {u : Site n → GLN}
    (hu : ∀ z, InBc y h μ z → u z ∈ G.carrier) (B : Form1 N n) :
    normC y h μ (AdF u B) = normC y h μ B := by
  have e : ∀ ν z, ‖restrictC y h μ (AdF u B) ν z‖ = ‖restrictC y h μ B ν z‖ := fun ν z => by
    by_cases hb : BondBc y h μ ν z
    · rw [restrictC_of_bond hb, restrictC_of_bond hb, AdF, GaugeGroup.opNorm_Ad (hu z hb.1)]
    · rw [restrictC_of_not_bond hb, restrictC_of_not_bond hb]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ν => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun z => ?_
    rw [e]; exact (norm_le_pi_norm (restrictC y h μ B ν) z).trans (norm_le_pi_norm (restrictC y h μ B) ν)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ν => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun z => ?_
    rw [← e]
    exact (norm_le_pi_norm (restrictC y h μ (AdF u B) ν) z).trans (norm_le_pi_norm (restrictC y h μ (AdF u B)) ν)

lemma AdF_deltaB (u : Site n → GLN) (b : Fin 4 × Site n) (Z : Mat) :
    AdF u (deltaB b Z) = deltaB b (Ad (u b.2) Z) := by
  funext ν z
  simp only [AdF, deltaB_apply]
  split_ifs with hb
  · rw [hb.2]
  · simp [Ad]

lemma norm_deltaB (b : Fin 4 × Site n) (Z : Mat) : ‖deltaB (N := N) b Z‖ = ‖Z‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ν => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun z => ?_
    rw [deltaB_apply]; split_ifs <;> simp
  · have := (norm_le_pi_norm (deltaB (N := N) b Z b.1) b.2).trans (norm_le_pi_norm (deltaB (N := N) b Z) b.1)
    rwa [deltaB_apply, if_pos ⟨rfl, rfl⟩] at this

variable (hn : 4 * h + 2 ≤ n)
include hn

/-- The central bond is a bond of `B¹(c)`. -/
lemma bondBc_bZero (y : Site n) (μ : Fin 4) : BondBc y h μ μ (zc y μ h) :=
  ⟨Or.inl (zc_Bm hn y μ), Or.inr (zc_add_unit_Bp hn y μ)⟩

lemma restrictC_deltaB_bZero (y : Site n) (μ : Fin 4) (Z : Mat) :
    restrictC y h μ (deltaB (bZero y μ h) Z) = deltaB (bZero y μ h) Z := by
  funext ν z
  by_cases hb : BondBc y h μ ν z
  · rw [restrictC_of_bond hb]
  · rw [restrictC_of_not_bond hb, deltaB_apply, if_neg]
    intro hc
    apply hb
    rw [hc.1, hc.2]
    exact bondBc_bZero hn y μ

lemma normC_deltaB_bZero (y : Site n) (μ : Fin 4) (Z : Mat) :
    normC y h μ (deltaB (N := N) (bZero y μ h) Z) = ‖Z‖ := by
  rw [normC, restrictC_deltaB_bZero hn, norm_deltaB]

/-! ### Locality -/

/-- **Locality**: the average of `c` depends only on the configuration on the bonds of `B¹(c)`. -/
lemma avgM_congrC {y : Site n} {μ : Fin 4} {V V' : Config N n}
    (hVV : ∀ ν z, BondBc y h μ ν z → V ν z = V' ν z) : avgM V y μ h = avgM V' y μ h :=
  avgM_local hn fun ν z hz hz' => hVV ν z ⟨hz, hz'⟩

lemma unitLog_congr {y : Site n} {μ : Fin 4} {V V' : Config N n} {B B' : Form1 N n}
    (hVV : ∀ ν z, BondBc y h μ ν z → V ν z = V' ν z) (hBB : ∀ ν z, BondBc y h μ ν z → B ν z = B' ν z) :
    unitLog V B y μ h = unitLog V' B' y μ h := by
  have h1 : avgM (moveC V B) y μ h = avgM (moveC V' B') y μ h :=
    avgM_congrC hn fun ν z hb => by simp only [moveC, hVV ν z hb, hBB ν z hb]
  simp only [unitLog, h1, avgM_congrC hn hVV]

lemma unitLog_restrict (y : Site n) (μ : Fin 4) (V : Config N n) (B : Form1 N n) :
    unitLog V B y μ h = unitLog V (restrictC y h μ B) y μ h :=
  unitLog_congr hn (fun _ _ _ => rfl) fun _ _ hb => (restrictC_of_bond hb B).symm

lemma Gfun_restrict (y : Site n) (μ : Fin 4) (A' B : Form1 N n) :
    Gfun y μ h A' B = Gfun y μ h (restrictC y h μ A') (restrictC y h μ B) :=
  unitLog_congr hn (fun ν z hb => by simp only [moveC, restrictC_of_bond hb]) fun _ _ hb =>
    (restrictC_of_bond hb B).symm

/-- **The matrix under the logarithm in `eq:unit-average-gauge`**: if `V^u = e^{iA}` on the bonds of `B¹(c)` and
`u(c₋) = id`, then `M(e^{iB}V)(c)M(V)(c)⁻¹ = M(e^{iB^u}e^{iA})(c)M(e^{iA})(c)⁻¹`. -/
lemma quot_reduce {y : Site n} {μ : Fin 4} {V : Config N n} {u : Site n → GLN} {A : Form1 N n}
    (hu0 : u y = 1) (hVA : ∀ ν z, BondBc y h μ ν z → (V.gauge u) ν z = expU (Complex.I • A ν z))
    (B : Form1 N n) : avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ =
      avgM (W2 A (AdF u B)) y μ h * (avgM (W2 A 0) y μ h)⁻¹ := by
  have hV' : ∀ ν z, BondBc y h μ ν z → (V.gauge u) ν z = moveC (oneC (N := N)) A ν z := fun ν z hb => by
    rw [hVA ν z hb]; simp [moveC, oneC]
  have h1 : avgM (moveC V B) y μ h = avgM (W2 A (AdF u B)) y μ h * u (cPlus y μ h) := by
    have e1 := avgM_gauge (moveC V B) u y μ h
    rw [← moveC_gauge, hu0, one_mul] at e1
    have e2 : avgM (moveC (V.gauge u) (AdF u B)) y μ h = avgM (W2 A (AdF u B)) y μ h :=
      avgM_congrC hn fun ν z hb => by simp only [W2, moveC, hV' ν z hb]
    rw [e2] at e1
    rw [e1]; group
  have h2 : avgM V y μ h = avgM (W2 A 0) y μ h * u (cPlus y μ h) := by
    have e1 := avgM_gauge V u y μ h
    rw [hu0, one_mul, avgM_congrC hn hV'] at e1
    rw [W2, moveC_zero, e1]; group
  rw [h1, h2]
  group

/-- **`eq:unit-average-gauge`**: if `V^u = e^{iA}` on the bonds of `B¹(c)` and `u(c₋) = id`, then
`F(V; B) = G(A, B^u)`. -/
lemma unitLog_reduce {y : Site n} {μ : Fin 4} {V : Config N n} {u : Site n → GLN} {A : Form1 N n}
    (hu0 : u y = 1) (hVA : ∀ ν z, BondBc y h μ ν z → (V.gauge u) ν z = expU (Complex.I • A ν z))
    (B : Form1 N n) : unitLog V B y μ h = Gfun y μ h A (AdF u B) := by
  have hV' : ∀ ν z, BondBc y h μ ν z → (V.gauge u) ν z = moveC (oneC (N := N)) A ν z := fun ν z hb => by
    rw [hVA ν z hb]; simp [moveC, oneC]
  have h1 : avgM (moveC V B) y μ h = avgM (W2 A (AdF u B)) y μ h * u (cPlus y μ h) := by
    have e1 := avgM_gauge (moveC V B) u y μ h
    rw [← moveC_gauge, hu0, one_mul] at e1
    have e2 : avgM (moveC (V.gauge u) (AdF u B)) y μ h = avgM (W2 A (AdF u B)) y μ h :=
      avgM_congrC hn fun ν z hb => by simp only [W2, moveC, hV' ν z hb]
    rw [e2] at e1
    rw [e1]; group
  have h2 : avgM V y μ h = avgM (moveC (oneC (N := N)) A) y μ h * u (cPlus y μ h) := by
    have e1 := avgM_gauge V u y μ h
    rw [hu0, one_mul, avgM_congrC hn hV'] at e1
    rw [e1]; group
  simp only [unitLog, Gfun, h1, h2, W2]
  congr 3
  group

lemma avgM_W2_restrict (y : Site n) (μ : Fin 4) (A' B : Form1 N n) :
    avgM (W2 A' B) y μ h = avgM (W2 (restrictC y h μ A') (restrictC y h μ B)) y μ h :=
  avgM_congrC hn fun ν z hb => by simp only [W2, moveC, restrictC_of_bond hb]

lemma Gfun_restrict_left (y : Site n) (μ : Fin 4) (A' B : Form1 N n) :
    Gfun y μ h A' B = Gfun y μ h (restrictC y h μ A') B :=
  unitLog_congr hn (fun ν z hb => by simp only [moveC, restrictC_of_bond hb]) fun _ _ _ => rfl

lemma Gfun_restrict_right (y : Site n) (μ : Fin 4) (A' B : Form1 N n) :
    Gfun y μ h A' B = Gfun y μ h A' (restrictC y h μ B) :=
  unitLog_congr hn (fun _ _ _ => rfl) fun _ _ hb => (restrictC_of_bond hb B).symm

omit hn in
/-- The configuration `(e^{iA'})^{u⁻¹}`, which satisfies the hypothesis of the lemma on every bond. -/
abbrev VA (u : Site n → GLN) (A' : Form1 N n) : Config N n :=
  (moveC (oneC (N := N)) A').gauge fun z => (u z)⁻¹

omit hn in
lemma VA_gauge (u : Site n → GLN) (A' : Form1 N n) (ν : Fin 4) (z : Site n) :
    ((VA u A').gauge u) ν z = expU (Complex.I • A' ν z) := by
  simp only [VA, Config.gauge, moveC, oneC, mul_one]
  group

end RetainedUnit
end CoreLean

end
