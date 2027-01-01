module

public import CoreLean.RelativeAverageLevels
public import CoreLean.WilsonLoop.Core.AdStableCurves
public import CoreLean.WilsonLoop.Core.AverageGaugeField
public import CoreLean.WilsonLoop.Core.ChangeOfBase
public import CoreLean.WilsonLoop.Core.FinerGauge
public import CoreLean.WilsonLoop.Core.StraightLiftPerturbation
public import CoreLean.WilsonLoop.Core.TwoLatticeProducts

/-!
# The pulled-back current at the moved gauge field

## Main definitions

* `ChangeOfBase.Data.based`: the forms `K₂`, `ψ₂`, `p₂` of the moved field, read at the old base.
* `ChangeOfBase.Data.defect`: the forms `K_Δ`, `ψ_Δ`, `p_Δ`.

## Main statements

* `ChangeOfBase.exists_defect_size`: the sizes of `K_Δ` and `ψ_Δ`.
* `ChangeOfBase.exists_defect_mem`: the values of `K_Δ` and `ψ_Δ` are in `𝔤ᶜ`.
* `ChangeOfBase.Data.movedForms_secondEntry`: the pulled-back current is the transform by `v` of
  the pair `(V, 𝐉_v)`.

## Implementation notes

The second entry at a bond based in `S` reads the coarse forms at the sites of `S` and next to
it. The forms `K_Δ` and `ψ_Δ` are therefore cut off outside `ChangeOfBase.Data.nbhd`, and `p_Δ`
outside `S`. The coarse lattice has the spacing `a₀`, so that the Hölder quotients are bounded
by the suprema (`SecondEntryForms.isOfSizeOn_univ_of_norm_le`).

## References

Supplement `lem:change-of-base`(iii), `eq:two-form-average`, `lem:form-lift`(iv).
Core `lem:covariance`, `prop:relative-average`(vii), `def:local-divergence-form`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset Complex

namespace CoreLean

open SpaceStability LatticePaths LatticeKappa Transports BlockHolonomies BlockPaths Blocks
open MultiscaleAverages RelativeAverage AverageHolo RegularAverages ConcretePairing

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The averages of the forms -/

namespace MultiscaleAverages

variable {h m k j : ℕ} {V V' : Config N (nn h m k j)} {K : Form2 N (nn h m k j)}
  {μ ν : Fin 4} {y : Site (nn h m k (j + 1))}

/-- The average of a `2`-form at a gauge field preserves every real subspace `E` which is stable
under `Ad` of `G`, as `𝔤` and `𝔤ᶜ` are (Supplement `eq:two-form-average`). -/
theorem Q2step_mem {E : Submodule ℝ Mat} (hE : ∀ W ∈ G.carrier, ∀ Z ∈ E, Ad W Z ∈ E)
    (hV : IsGField G V) (hK : ∀ x : Pts h, ∀ a < 2 * h + 1, ∀ b < 2 * h + 1,
      K μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν) ∈ E) :
    Q2step h m k j V K μ ν y ∈ E := by
  have hs (n : ℕ) {Z : Mat} (hZ : Z ∈ E) : (n : ℂ)⁻¹ • Z ∈ E := by
    have := E.smul_mem (n : ℝ)⁻¹ hZ
    rwa [← Complex.coe_smul, ofReal_inv, ofReal_natCast] at this
  rw [Q2step_apply, WilsonLoop.meanTransport, ← Nat.cast_pow]
  exact hs _ (hs _ (E.sum_mem fun x _ ↦ E.sum_mem fun a ha ↦ E.sum_mem fun b hb ↦
    hE _ (hV.hol_mem _) _ (hK x a (mem_range.1 ha) b (mem_range.1 hb))))

/-- The average of a `2`-form preserves `𝔤ᶜ` (Supplement `eq:two-form-average`). -/
theorem Q2step_mem_lieC (hG : G.LieInput) (hV : IsGField G V)
    (hK : ∀ x : Pts h, ∀ a < 2 * h + 1, ∀ b < 2 * h + 1,
      K μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν) ∈ G.lieC) :
    Q2step h m k j V K μ ν y ∈ G.lieC :=
  Q2step_mem (E := (G.lieCSubmodule hG).restrictScalars ℝ)
    (fun _ hW _ hZ ↦ G.Ad_mem_lieC_of_mem_carrier hW hZ) hV hK

/-- The average of a `2`-form is a `2`-form (Supplement `eq:two-form-average`). -/
theorem Q2step_swap
    (hK : ∀ x : Pts h, ∀ a < 2 * h + 1, ∀ b < 2 * h + 1,
      K ν μ (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν) =
        -K μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν)) :
    Q2step h m k j V K ν μ y = -Q2step h m k j V K μ ν y := by
  simp only [Q2step_apply, WilsonLoop.meanTransport, ← smul_neg, ← sum_neg_distrib]
  congr 2
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [add_right_comm, hK x a (mem_range.1 ha) b (mem_range.1 hb), Ad_neg]

/-- The average of a `2`-form at a gauge field is bounded by the supremum of the form. -/
theorem norm_Q2step_le (hV : V.IsGaugeField) {D : ℝ} (hD : 0 ≤ D)
    (hK : ∀ x : Pts h, ∀ a < 2 * h + 1, ∀ b < 2 * h + 1,
      ‖K μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν)‖ ≤ D) :
    ‖Q2step h m k j V K μ ν y‖ ≤ D := by
  have := WilsonLoop.norm_Q2step_sub_map_le V V K K 0 μ ν y hD fun x a ha b hb z hz ↦ by
    subst hz
    rw [LinearMap.zero_apply, sub_zero, uG, SupportCont.opNorm_Ad_unitary (hol_isU hV _)]
    exact hK x a ha b hb
  simpa using this

/-- **The averages of a `2`-form at two gauge fields which are close on the box of the plaquette**
(Supplement `eq:two-form-average`, `prop:two-run-gradients`): the transports run along paths of at
most `4L` bonds of the box. -/
theorem norm_Q2step_sub_Q2step_le_of_boxR [NeZero N] (hj : j < k) (hV : V.IsGaugeField)
    (hV' : V'.IsGaugeField) {ε D : ℝ} (hε₀ : 0 ≤ ε)
    (hε : ∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) →
      z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) → ‖(V ρ z : Mat) - V' ρ z‖ ≤ ε)
    (hne : μ ≠ ν)
    (hK : ∀ x : Pts h, ∀ a < 2 * h + 1, ∀ b < 2 * h + 1,
      ‖K μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν)‖ ≤ D) :
    ‖Q2step h m k j V K μ ν y - Q2step h m k j V' K μ ν y‖ ≤ 8 * (2 * h + 1 : ℕ) * ε * D := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hK (ctr h) 0 (by omega) 0 (by omega))
  refine WilsonLoop.norm_Q2step_sub_map_le V V' K K LinearMap.id μ ν y (by positivity)
    fun x a ha b hb z hz ↦ ?_
  subst hz
  obtain ⟨hlen, hbox⟩ := WilsonLoop.square_path_bounds hj (up h m k j y) hne x ha hb
  have hhol := Config.norm_hol_sub_hol_le (fun b _ ↦ (val_isU hV' b).norm_le_one)
    (fun b _ ↦ (val_isU hV b).norm_le_one)
    fun t ht ↦ Config.norm_val_sub_val_le hV hV' hε (hbox t ht).1 (hbox t ht).2
  refine (norm_Ad_sub_Ad_le (hol_isU hV _) (hol_isU hV' _) _).trans ?_
  calc _ ≤ 2 * ((4 * (2 * h + 1) : ℕ) * ε) * D := by
        gcongr
        · exact hhol.trans (by gcongr)
        · exact hK x a ha b hb
    _ = _ := by push_cast; ring

/-- **The averages of a `2`-form at two gauge fields** (Supplement `lem:change-of-base`(iii), the
operators): the transports run along paths of at most `4L` bonds. -/
theorem norm_Q2step_sub_Q2step_le [NeZero N] (hj : j < k) (hV : V.IsGaugeField)
    (hV' : V'.IsGaugeField) {ε D : ℝ} (hε : ∀ ρ z, ‖(V ρ z : Mat) - V' ρ z‖ ≤ ε) (hne : μ ≠ ν)
    (hK : ∀ x : Pts h, ∀ a < 2 * h + 1, ∀ b < 2 * h + 1,
      ‖K μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν)‖ ≤ D) :
    ‖Q2step h m k j V K μ ν y - Q2step h m k j V' K μ ν y‖ ≤ 8 * (2 * h + 1 : ℕ) * ε * D :=
  norm_Q2step_sub_Q2step_le_of_boxR hj hV hV' ((norm_nonneg _).trans (hε 0 0))
    (fun ρ z _ _ ↦ hε ρ z) hne hK

end MultiscaleAverages

/-- A block average preserves `𝔤ᶜ` where the transports lie in `G` (Core `eq:block-average`). -/
theorem RelativeAverage.blockAvg_mem_lieC (hG : G.LieInput) {n h : ℕ} [NeZero n] {V : Config N n}
    {y : Site n} (hT : ∀ x, trans V y h x ∈ G.carrier) {l : Form0 N n}
    (hl : ∀ x : Pts h, l (ofs y (offP h x)) ∈ G.lieC) : blockAvg V l y h ∈ G.lieC :=
  blockAvg_mem_of_adStabilizer (W := G.lieCSubmodule hG)
    (fun x ↦ GaugeGroup.carrier_le_adStabilizer_lieC hG (hT x)) hl

/-- A block average is bounded by the supremum of the form on the block where the transports
lie in `G` (Core `eq:block-average`). -/
theorem RelativeAverage.norm_blockAvg_le {n h : ℕ} [NeZero n] {V : Config N n}
    {y : Site n} (hT : ∀ x, trans V y h x ∈ G.carrier) {l : Form0 N n} {D : ℝ}
    (hl : ∀ x : Pts h, ‖l (ofs y (offP h x))‖ ≤ D) : ‖blockAvg V l y h‖ ≤ D := by
  have h₁ := norm_sum_le_of_le (univ : Finset (Pts h)) (f := fun x ↦
    Ad (trans V y h x) (l (ofs y (offP h x)))) (n := fun _ ↦ D) fun x _ ↦ by
      rw [SmallPlaquettes.norm_Ad_unitary G (hT x)]
      exact hl x
  rw [sum_const, card_univ, card_pts, nsmul_eq_mul] at h₁
  rw [blockAvg, norm_smul, norm_inv, norm_pow, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast h₁

/-- `D^*_U K` has its values in `𝔤ᶜ` at a bond where the links it reads lie in `G`
(Core `def:differences`). -/
theorem Ds2_mem_lieC (hG : G.LieInput) {n : ℕ} {a : ℂ} {U : Config N n} {K : Form2 N n}
    {μ : Fin 4} {x : Site n} (hU : ∀ ν, U ν (x - unit n ν) ∈ G.carrier)
    (hK : ∀ ν, ν ≠ μ → K ν μ x ∈ G.lieC ∧ K ν μ (x - unit n ν) ∈ G.lieC) :
    Ds2 a U K μ x ∈ G.lieC := by
  refine (G.lieCSubmodule hG).sum_mem fun ν _ ↦ ?_
  split_ifs with hν
  · exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
      (G.Ad_mem_lieC_of_mem_carrier (G.carrier.inv_mem (hU ν)) (hK ν hν).2) (hK ν hν).1)
  · exact (G.lieCSubmodule hG).zero_mem

/-- `D_U ψ` has its values in `𝔤ᶜ` at a bond where the link lies in `G`
(Core `def:differences`). -/
theorem D0_mem_lieC (hG : G.LieInput) {n : ℕ} {a : ℂ} {U : Config N n} {ψ : Form0 N n}
    {μ : Fin 4} {x : Site n} (hU : U μ x ∈ G.carrier) (hψ : ψ x ∈ G.lieC)
    (hψ' : ψ (x + unit n μ) ∈ G.lieC) : D0 a U ψ μ x ∈ G.lieC :=
  (G.lieCSubmodule hG).smul_mem _
    ((G.lieCSubmodule hG).sub_mem (G.Ad_mem_lieC_of_mem_carrier hU hψ') hψ)

/-- `D_U A` has its values in `𝔤ᶜ` at a plaquette where the links it reads lie in `G`
(Core `def:differences`). -/
theorem D1_mem_lieC (hG : G.LieInput) {n : ℕ} {a : ℂ} {U : Config N n} {A : Form1 N n}
    {μ ν : Fin 4} {x : Site n} (hU : ∀ κ, U κ x ∈ G.carrier) (hA : ∀ κ, A κ x ∈ G.lieC)
    (hA' : ∀ κ κ', A κ (x + unit n κ') ∈ G.lieC) : D1 a U A μ ν x ∈ G.lieC :=
  (G.lieCSubmodule hG).sub_mem (D0_mem_lieC hG (hU μ) (hA ν) (hA' ν μ))
    (D0_mem_lieC hG (hU ν) (hA μ) (hA' μ ν))

namespace WilsonLoop

/-! ### The Hölder quotients on the lattice of the first scale -/

/-- **On the lattice of spacing `a₀` the Hölder quotients are bounded by the suprema**
(Supplement `lem:change-of-base`(iii)): two distinct sites are at the distance at least `a₀`, so
that forms with the suprema `a_j²‖K‖, a_j²‖ψ‖ ≤ M` have quotients at most
`2 (a_j / a₀)^β M`. -/
theorem SecondEntryForms.isOfSizeOn_univ_of_norm_le {S : Scales} {F : SecondEntryForms N S.size}
    {U : Config N S.size} (hU : U.IsGaugeField) {j : ℕ} {β M γ : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hγ : M ≤ γ) (hγ' : 2 * M * ((S.L : ℝ) ^ j) ^ β ≤ γ)
    (hK : ∀ μ ν x, S.spacing j ^ 2 * ‖F.K μ ν x‖ ≤ M)
    (hψ : ∀ x, S.spacing j ^ 2 * ‖F.ψ x‖ ≤ M)
    (hp : ∀ μ x, S.spacing j ^ 3 * ‖F.p μ x‖ ≤ γ) :
    F.IsOfSizeOn U univ univ j β γ := by
  have ha := S.spacing_pos j
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.L_pos) j
  have key {ι : Type} (cell : ι → Set (Fin 4 → ℤ)) (f : ι → Form0 N S.size)
      (hf : ∀ i x, S.spacing j ^ 2 * ‖f i x‖ ≤ M) :
      HolderBoundOn U univ univ (S.L ^ j) cell f (γ / S.spacing j ^ 2) β := by
    intro i x x' p _ _ _ hd _ _
    have h₁ : ‖Ad (U.hol p) (f i x') - f i x‖ ≤ 2 * M / S.spacing j ^ 2 := by
      rw [le_div_iff₀' (by positivity)]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
      rw [SupportCont.opNorm_Ad_unitary (hol_isU hU _), mul_add]
      linarith [hf i x, hf i x']
    have hd' : (1 : ℝ) ≤ (d1 x x' : ℝ) ^ β :=
      Real.one_le_rpow (by exact_mod_cast hd) hβ
    refine h₁.trans ?_
    rw [Nat.cast_pow, Real.div_rpow (by positivity) hL.le, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2 * M * (S.spacing j ^ 2 * ((S.L : ℝ) ^ j) ^ β)
        = (2 * M * ((S.L : ℝ) ^ j) ^ β) * 1 * S.spacing j ^ 2 := by ring
      _ ≤ γ * (d1 x x' : ℝ) ^ β * S.spacing j ^ 2 := by
          gcongr
          exact hM.trans hγ
  exact ⟨fun x _ μ ν _ ↦ (hK μ ν x).trans hγ, key _ _ fun i ↦ hK i.1 i.2,
    fun x _ _ ↦ (hψ x).trans hγ, key _ _ fun _ ↦ hψ, fun b _ _ ↦ hp b.1 b.2⟩

namespace ChangeOfBase

variable {h m k : ℕ} [NeZero h] [NeZero m] {β c : ℝ}

local notation "Fine" => nn h m (k + 1) 0
local notation "Coarse" => nn h m (k + 1) 1
local notation "liftSite" => up h m (k + 1) 0
local notation "L" => (2 * h + 1 : ℕ)
local notation "fine" => grid h m (k + 1)
local notation "coarse" => grid h m k

/-- The scale `j` of run A is the scale `j + 1` of run B (Supplement `def:two-local-sequences`). -/
theorem grid_spacing (j : ℕ) :
    (grid h m k).spacing j = (grid h m (k + 1)).spacing (j + 1) := by
  simp only [Scales.spacing, grid, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

namespace Data

variable (D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c)

/-! ### The forms -/

/-- The average `Ũ = M(U)`, with its sites indexed as the coarse sites of run B. -/
def avgU : Config N Coarse := firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) D.U

/-- The average `M(U')` of the moved field, with its sites indexed as the coarse sites of run B. -/
def avgMoved : Config N Coarse := firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) D.moved

/-- The forms `K₂`, `ψ₂`, `p₂` of Supplement `lem:change-of-base`(iii): the forms of run A at
the moved field, transported by `v⁻¹`, taken at the first corner, the site and the first end. -/
def based : SecondEntryForms N Coarse where
  K μ ν y := Ad (D.v y)⁻¹ (D.movedForms.K μ ν y)
  ψ y := Ad (D.v y)⁻¹ (D.movedForms.ψ y)
  p μ y := Ad (D.v y)⁻¹ (D.movedForms.p μ y)

/-- The forms `K_Δ`, `ψ_Δ`, `p_Δ` of Supplement `lem:change-of-base`(iii). -/
def defect : SecondEntryForms N Coarse where
  K := D.based.K - (averageForms D.U D.F).K
  ψ := D.based.ψ - (averageForms D.U D.F).ψ
  p := D.based.p - (averageForms D.U D.F).p -
    (Ds2 ((coarse).spacing 0) D.avgU D.based.K - Ds2 ((coarse).spacing 0) D.V D.based.K) -
    (D0 ((coarse).spacing 0) D.avgU D.based.ψ - D0 ((coarse).spacing 0) D.V D.based.ψ)

open Classical in
/-- The forms `K_Δ`, `ψ_Δ`, `p_Δ` where the second entries at the bonds based in `S` read them. -/
def defectOn : SecondEntryForms N Coarse where
  K μ ν z := if z ∈ D.nbhd then D.defect.K μ ν z else 0
  ψ z := if z ∈ D.nbhd then D.defect.ψ z else 0
  p μ z := if z ∈ D.S then D.defect.p μ z else 0

variable {D}

theorem defectOn_K {z : Site Coarse} (hz : z ∈ D.nbhd) (μ ν : Fin 4) :
    D.defectOn.K μ ν z = D.based.K μ ν z - (averageForms D.U D.F).K μ ν z := ite_eq_left hz

theorem defectOn_ψ {z : Site Coarse} (hz : z ∈ D.nbhd) :
    D.defectOn.ψ z = D.based.ψ z - (averageForms D.U D.F).ψ z := ite_eq_left hz

variable (D) in
/-- The `2`-form `K₂` is the average of `K` at `U` and the form `K_Δ`. -/
theorem based_K_eq (μ ν : Fin 4) (z : Site Coarse) : D.based.K μ ν z =
    Q2step h m (k + 1) 0 D.U D.F.K μ ν z + D.defect.K μ ν z := (add_sub_cancel _ _).symm

variable (D) in
/-- The `0`-form `ψ₂` is the average of `ψ` at `U` and the form `ψ_Δ`. -/
theorem based_ψ_eq (z : Site Coarse) : D.based.ψ z =
    SequenceOperators.QpStep h m (k + 1) 0 D.U D.F.ψ z + D.defect.ψ z :=
  (add_sub_cancel _ _).symm

variable (D) in
/-- The moved forms are the transforms of the forms at the old base. -/
theorem movedForms_K : D.movedForms.K = AdF2 D.v D.based.K := by
  funext μ ν y
  simp only [AdF2, based, ← Ad_mul, mul_inv_cancel, Ad_one]

variable (D) in
theorem movedForms_ψ : D.movedForms.ψ = AdF0 D.v D.based.ψ := by
  funext y
  simp only [AdF0, based, ← Ad_mul, mul_inv_cancel, Ad_one]

/-- The averaged forms and the forms of the defect have the second entry of the forms at the old
base in the differences which a bond based in `S` reads. -/
theorem secondEntry_add_defectOn {y : Site Coarse} (hy : y ∈ D.S) (μ : Fin 4)
    (W : Config N Coarse) (a : ℂ) :
    Ds2 a W (averageForms D.U D.F + D.defectOn).K μ y = Ds2 a W D.based.K μ y ∧
      D0 a W (averageForms D.U D.F + D.defectOn).ψ μ y = D0 a W D.based.ψ μ y := by
  have hK {z} (hz : z ∈ D.nbhd) (ν) :
      (averageForms D.U D.F + D.defectOn).K ν μ z = D.based.K ν μ z := by
    rw [SecondEntryForms.add_K, Pi.add_apply, Pi.add_apply, Pi.add_apply, defectOn_K hz,
      add_sub_cancel]
  have hψ {z} (hz : z ∈ D.nbhd) :
      (averageForms D.U D.F + D.defectOn).ψ z = D.based.ψ z := by
    rw [SecondEntryForms.add_ψ, Pi.add_apply, defectOn_ψ hz, add_sub_cancel]
  refine ⟨Ds2_congr_stencil (fun _ _ ↦ rfl) fun ν _ ↦
    ⟨hK (D.mem_nbhd hy) ν, hK (D.sub_mem_nbhd hy ν) ν⟩, ?_⟩
  simp only [D0, Dfw, hψ (D.mem_nbhd hy), hψ (D.add_mem_nbhd hy μ)]

/-- **The pulled-back current is the transform of the pair `(V, 𝐉_v)`** (Supplement
`lem:change-of-base`(iii)): the averaged field is `V^v` at the bonds which are read. -/
theorem movedForms_secondEntry {y : Site Coarse} (hy : y ∈ D.S) (μ : Fin 4)
    (hV : ∀ z ∈ D.nbhd, ∀ ν, D.avgMoved ν z = D.V.gauge D.v ν z) :
    D.movedForms.secondEntry ((coarse).spacing 0) D.avgMoved μ y =
      Ad (D.v y) (D.based.secondEntry ((coarse).spacing 0) D.V μ y) := by
  have h₁ : Ds2 ((coarse).spacing 0) D.avgMoved D.movedForms.K μ y =
      Ad (D.v y) (Ds2 ((coarse).spacing 0) D.V D.based.K μ y) := by
    rw [Ds2_congr_stencil (U' := D.V.gauge D.v) (K' := D.movedForms.K)
      (fun ν _ ↦ hV _ (D.sub_mem_nbhd hy ν) ν) fun _ _ ↦ ⟨rfl, rfl⟩, movedForms_K]
    exact congrFun₂ (Ds2_gauge _ _ _ _) μ y
  have h₂ : D0 ((coarse).spacing 0) D.avgMoved D.movedForms.ψ μ y =
      Ad (D.v y) (D0 ((coarse).spacing 0) D.V D.based.ψ μ y) := by
    have e : D0 ((coarse).spacing 0) D.avgMoved D.movedForms.ψ μ y =
        D0 ((coarse).spacing 0) (D.V.gauge D.v) D.movedForms.ψ μ y := by
      simp only [D0, Dfw, hV y (D.mem_nbhd hy) μ]
    rw [e, movedForms_ψ]
    exact congrFun₂ (D0_gauge _ _ _ _) μ y
  simp only [SecondEntryForms.secondEntry, Pi.add_apply, h₁, h₂, Ad_add]
  simp only [based, ← Ad_mul, mul_inv_cancel, Ad_one]

/-! ### What the averages read -/

theorem ofs_mem_X {z : Site Coarse} (hz : z ∈ D.nbhd) {w : Fin 4 → ℤ}
    (hw : ∀ i, |w i| ≤ 5 * (L : ℤ)) : ofs (liftSite z) w ∈ D.X :=
  (D.near_nbhd hz).1 ⟨w, fun i ↦ abs_le.1 (hw i), rfl⟩

/-- The points of the block of a site of the neighbourhood lie in `X`. -/
theorem block_mem_X {z : Site Coarse} (hz : z ∈ D.nbhd) (x : Pts h) :
    ofs (liftSite z) (offP h x) ∈ D.X :=
  ofs_mem_X hz fun i ↦ by
    obtain ⟨h₁, h₂⟩ := offP_inM h x i
    rw [abs_le]
    push_cast
    constructor <;> linarith

/-- The plaquettes of the average of a `2`-form at a site of the neighbourhood lie in `X`
(Supplement `eq:two-form-average`). -/
theorem square_subset_X {z : Site Coarse} (hz : z ∈ D.nbhd) (μ ν : Fin 4) (x : Pts h) {a b : ℕ}
    (ha : a < 2 * h + 1) (hb : b < 2 * h + 1) :
    plaqCorners (ofs (liftSite z) (offP h x) + a • unit _ μ + b • unit _ ν) μ ν ⊆ D.X := by
  have key {a' b' : ℕ} (ha' : a' ≤ L) (hb' : b' ≤ L) :
      ofs (liftSite z) (offP h x) + a' • unit _ μ + b' • unit _ ν ∈ D.X := by
    rw [← ofs_sq]
    refine ofs_mem_X hz fun i ↦ ?_
    obtain ⟨h₁, h₂⟩ := offP_inM h x i
    simp only [Pi.add_apply, Pi.single_apply]
    rw [abs_le]
    split_ifs <;> constructor <;> push_cast <;> omega
  refine plaqCorners_subset_iff.2 ⟨key ha.le hb.le, ?_, ?_, ?_⟩
  · convert key (a' := a + 1) (b' := b) ha hb.le using 1
    rw [succ_nsmul]
    abel
  · convert key (a' := a) (b' := b + 1) ha.le hb using 1
    rw [succ_nsmul]
    abel
  · convert key (a' := a + 1) (b' := b + 1) ha hb using 1
    rw [succ_nsmul, succ_nsmul]
    abel

/-! ### The moved field -/

variable (D) in
theorem isGField_moved : IsGField G D.moved := fun μ x ↦
  G.carrier.mul_mem ((D.real μ x).2 _) (D.gauge μ x)

variable (D) in
/-- The move of a bond variable is at most `a_{-1}‖A'‖`. -/
theorem norm_moved_sub_le (μ : Fin 4) (x : Site Fine) :
    ‖(D.moved μ x : Mat) - D.U μ x‖ ≤ (fine).spacing 0 * ‖D.A‖ := by
  have ha := (fine).spacing_pos 0
  have hA := G.smul_mem_lie (D.real μ x) ((fine).spacing 0)
  rw [moved, expMul, Units.val_mul, ← sub_one_mul,
    CStarRing.norm_mul_mem_unitary _ (D.gauge.gauge μ x), mul_smul]
  refine (norm_expU_I_smul_sub_one_le hA.1).trans ?_
  rw [norm_smul, norm_real, Real.norm_of_nonneg ha.le]
  exact mul_le_mul_of_nonneg_left (Form1.norm_apply_le D.A μ x) ha.le

variable (D) in
/-- The move of a bond variable is at most `(a₀ / a_j) ϱ`. -/
theorem spacing_mul_norm_A_le : (fine).spacing 0 * ‖D.A‖ ≤
    (coarse).spacing 0 / (coarse).spacing D.j * D.ρ := by
  have hj := (coarse).spacing_pos D.j
  have h₁ : (fine).spacing 0 ≤ (coarse).spacing 0 :=
    ((fine).spacing_monotone (Nat.zero_le 1)).trans_eq (grid_spacing 0).symm
  have h₂ : (coarse).spacing D.j * ‖D.A‖ ≤ D.ρ := by
    rw [grid_spacing]
    exact D.move
  calc _ ≤ (coarse).spacing 0 * ‖D.A‖ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
    _ = (coarse).spacing 0 / (coarse).spacing D.j * ((coarse).spacing D.j * ‖D.A‖) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (div_pos ((coarse).spacing_pos 0) hj).le

variable (D) in
theorem ρ_nonneg : 0 ≤ D.ρ :=
  (mul_nonneg ((fine).spacing_pos _).le (norm_nonneg _)).trans D.move

variable (D) in
/-- The two lattices share the data scale (Supplement `lem:change-of-base`(iii)).
The fine spacing ratio is bounded by the coarse one and hence by its powers `β' ≤ 1`. The
exponent is independent of the Hölder exponent of the data. -/
theorem spacing_ratios {β' : ℝ} (hβ : β' ≤ 1) :
    (fine).spacing 0 / (fine).spacing (D.j + 1) ≤ (coarse).spacing 0 / (fine).spacing (D.j + 1) ∧
      (coarse).spacing 0 / (fine).spacing (D.j + 1) ≤ 1 ∧
      (coarse).spacing 0 / (fine).spacing (D.j + 1) ≤
        ((coarse).spacing 0 / (fine).spacing (D.j + 1)) ^ β' := by
  have hr := (fine).spacing_pos (D.j + 1)
  have ha : (coarse).spacing 0 = (fine).spacing 1 := grid_spacing 0
  have hq := div_pos ((coarse).spacing_pos 0) hr
  have hq' : (coarse).spacing 0 / (fine).spacing (D.j + 1) ≤ 1 :=
    (div_le_one hr).2 (ha.trans_le ((fine).spacing_monotone (by omega)))
  exact ⟨div_le_div_of_nonneg_right
    (((fine).spacing_monotone (Nat.zero_le 1)).trans_eq ha.symm) hr.le, hq',
    by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq hq' hβ⟩

/-- The plaquettes of the moved field are small as well (Supplement
`lem:change-of-base`(iv)). -/
theorem plaqBoundHS_moved [NeZero N] (hc : c ≤ 1) {R : Set (Site Fine)} (hR : R ⊆ D.X)
    (hU : PlaqBoundHS D.U R (4 * c)) : PlaqBoundHS D.moved R (8 * c) := by
  intro μ ν x hx
  have ha := (fine).spacing_pos 0
  have hr := (fine).spacing_pos (D.j + 1)
  have hq : (fine).spacing 0 / (fine).spacing (D.j + 1) ≤ 1 :=
    (div_le_one hr).2 ((fine).spacing_monotone (Nat.zero_le _))
  have hx' : PlaqIn D.X μ ν x := ⟨hR hx.1, hR hx.2.1, hR hx.2.2.1, hR hx.2.2.2⟩
  have h₁ := hs_plaq_expMul_sub_one_le_add_four_mul
    (α := 4 * c / ((fine).spacing 0 / (fine).spacing (D.j + 1)) ^ 2)
    ha hr (D.ρ_le.trans hc) D.gauge D.real
    (fun μ x ↦ (mul_le_mul_of_nonneg_left (Form1.norm_apply_le D.A μ x) hr.le).trans D.move)
    (D.grad _ _ _ hx') (D.grad _ _ _ hx'.swap)
    ((hU μ ν x hx).trans_eq (div_mul_cancel₀ _ (by positivity)).symm)
  rw [add_mul, div_mul_cancel₀ _ (by positivity)] at h₁
  refine h₁.trans ?_
  have h₂ : 4 * D.ρ * ((fine).spacing 0 / (fine).spacing (D.j + 1)) ^ 2 ≤ 4 * D.ρ :=
    mul_le_of_le_one_right (mul_nonneg (by norm_num) D.ρ_nonneg)
      (pow_le_one₀ (by positivity) hq)
  linarith [D.ρ_le]

/-- The box of an average at a site of the neighbourhood lies in `X`. -/
theorem boxR_subset_X {z : Site Coarse} (hz : z ∈ D.nbhd) (μ : Fin 4) :
    boxR (liftSite z) (loD h) (hiD h μ μ) ⊆ D.X := by
  rintro _ ⟨w, hw, rfl⟩
  refine ofs_mem_X hz fun i ↦ ?_
  have hi := hw i
  simp only [loD, hiD] at hi
  rw [abs_le]
  split_ifs at hi <;> push_cast <;> constructor <;> omega

end Data

/-! ### The sizes and the values of `K_Δ` and `ψ_Δ` -/

private theorem four_mul_add_four_le_fine (h m k : ℕ) [NeZero h] [NeZero m] :
    4 * h + 4 ≤ nn h m (k + 1) 0 :=
  four_mul_add_four_le_nn (NeZero.pos h) (NeZero.pos m) (Nat.succ_pos k)

/-- The transports of the block averages lie in `G` at both fields
(Supplement `lem:change-of-base`(iii), Core `prop:relative-average`). -/
theorem exists_trans_mem [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ)
    [NeZero h] :
    ∃ d : ℝ, 0 < d ∧ ∀ {c β : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c), ∀ z ∈ D.nbhd,
        ∀ x : Pts h, trans D.U (up h m (k + 1) 0 z) h x ∈ G.carrier ∧
          trans D.moved (up h m (k + 1) 0 z) h x ∈ G.carrier := by
  obtain ⟨d, hd, H⟩ := trans_mem_G G hG h 0
  refine ⟨min (d / 8) 1, by positivity, ?_⟩
  intro c β hc hcd m k _ D z hz x
  have h₁ : 8 * c ≤ d := by linarith [hcd.trans (min_le_left _ _)]
  have hU := D.plaqBoundHS hz 0
  have key {V : Config N (nn h m (k + 1) 0)} (hV : IsGField G V)
      (hP : PlaqBoundHS V (boxR (up h m (k + 1) 0 z) (loD h) (hiD h 0 0)) (8 * c)) :
      trans V (up h m (k + 1) 0 z) h x ∈ G.carrier := by
    simpa only [endW, Bool.false_eq_true, ite_false, ofs_zero] using
      H V hV (four_mul_add_four_le_fine h m k) _ (8 * c) (by positivity) h₁ hP false x
  exact ⟨key D.gauge (hU.mono subset_rfl (by linarith)), key D.isGField_moved
    (Data.plaqBoundHS_moved (hcd.trans (min_le_right _ _)) (Data.boxR_subset_X hz 0) hU)⟩

/-- `Ad_{g⁻¹} X` and `Y` are close if `g` is close to `1` and `X` to `Y`. -/
private theorem norm_Ad_inv_sub_le {g : GLN} (hg : IsU g) (X Y : Mat) :
    ‖Ad g⁻¹ X - Y‖ ≤ 2 * ‖(g : Mat) - 1‖ * ‖X‖ + ‖X - Y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ X _).trans (add_le_add_left ?_ _)
  rw [← norm_inv_sub_one' hg]
  exact norm_Ad_sub_le_of_isU hg.inv X

/-- The suprema of the fine forms in the units of run A. -/
private theorem norm_le_of_scaled (D : Data (h := h) (m := m) (k := k) G β c) {X : Mat}
    (hX : (grid h m (k + 1)).spacing (D.j + 1) ^ 2 * ‖X‖ ≤ D.γ) :
    ‖X‖ ≤ D.γ / (grid h m k).spacing D.j ^ 2 := by
  have hj := (grid h m k).spacing_pos D.j
  rwa [le_div_iff₀' (by positivity), grid_spacing]

/-- The averages of the `2`-form at the moved field and at the field, at a site which the
second entry reads (Supplement `lem:change-of-base`(iii), the operators). -/
theorem norm_averageForms_K_sub_le [NeZero N] (D : Data (h := h) (m := m) (k := k) G β c)
    {z : Site (nn h m (k + 1) 1)} (hz : z ∈ D.nbhd) (μ ν : Fin 4) :
    ‖D.movedForms.K μ ν z‖ ≤ D.γ / (grid h m k).spacing D.j ^ 2 ∧
      ‖D.movedForms.K μ ν z - (averageForms D.U D.F).K μ ν z‖ ≤
        8 * (2 * h + 1 : ℕ) * ((grid h m (k + 1)).spacing 0 * ‖D.A‖) *
          (D.γ / (grid h m k).spacing D.j ^ 2) := by
  have hj := (grid h m k).spacing_pos D.j
  have hγ := D.γ_nonneg
  have ha := (grid h m (k + 1)).spacing_pos 0
  have hU' := D.isGField_moved.gauge
  have hX (μ ν : Fin 4) (x : Pts h) (a : ℕ) (ha : a < 2 * h + 1) (b : ℕ) (hb : b < 2 * h + 1) :=
    Data.square_subset_X hz μ ν x ha hb
  have hK (x : Pts h) (a : ℕ) (ha : a < 2 * h + 1) (b : ℕ) (hb : b < 2 * h + 1) :=
    norm_le_of_scaled D (D.size.K_le _ (hX μ ν x a ha b hb (mem_plaqCorners_self _ _ _)) μ ν
      (hX μ ν x a ha b hb))
  refine ⟨norm_Q2step_le hU' (by positivity) hK, ?_⟩
  change ‖Q2step h m (k + 1) 0 D.moved D.F.K μ ν z - Q2step h m (k + 1) 0 D.U D.F.K μ ν z‖ ≤ _
  obtain rfl | hne := eq_or_ne μ ν
  · have h₀ (V : Config N (nn h m (k + 1) 0)) : Q2step h m (k + 1) 0 V D.F.K μ μ z = 0 := by
      have e := Q2step_swap (V := V) fun x a ha b hb ↦
        D.forms.K_antisymm _ _ _ (hX μ μ x a ha b hb)
      have h₂ : (2 : ℂ) • Q2step h m (k + 1) 0 V D.F.K μ μ z = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.1 e
      exact (smul_eq_zero.1 h₂).resolve_left two_ne_zero
    rw [h₀, h₀, sub_zero, norm_zero]
    positivity
  · exact norm_Q2step_sub_Q2step_le (Nat.succ_pos k) hU' D.gauge.gauge D.norm_moved_sub_le hne hK

/-- The block averages of the `0`-form at the moved field and at the field, at a site which the
second entry reads (Supplement `lem:change-of-base`(iii), the operators; Core
`prop:relative-average`(vii)). -/
theorem exists_norm_averageForms_ψ_sub_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) [NeZero h] :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ {c β : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c), ∀ z ∈ D.nbhd,
        ‖D.movedForms.ψ z‖ ≤ D.γ / (grid h m k).spacing D.j ^ 2 ∧
        ‖D.movedForms.ψ z - (averageForms D.U D.F).ψ z‖ ≤
          C * ((grid h m (k + 1)).spacing 0 * ‖D.A‖) *
            (D.γ / (grid h m k).spacing D.j ^ 2) := by
  classical
  obtain ⟨d₂, C₂, hd₂, hC₂, Hψ⟩ := relative_average_vii_Q'_uniform (N := N) h
  obtain ⟨d₃, hd₃, Ht⟩ := exists_trans_mem G hG h
  refine ⟨min (d₂ / 4) d₃, C₂, by positivity, hC₂, ?_⟩
  intro c β hc hcd m k _ D z hz
  have hc₂ := hcd.trans (min_le_left _ _)
  have ha := (grid h m (k + 1)).spacing_pos 0
  have hj := (grid h m k).spacing_pos D.j
  have hγ := D.γ_nonneg
  set M := D.γ / (grid h m k).spacing D.j ^ 2
  have hM₀ : 0 ≤ M := by positivity
  -- the form cut off outside `X`
  set l : Form0 N (nn h m (k + 1) 0) := fun x ↦ if x ∈ D.X then D.F.ψ x else 0
  have hl : ‖l‖ ≤ M := (pi_norm_le_iff_of_nonneg hM₀).2 fun x ↦ by
    simp only [l]
    split_ifs with hx
    · exact norm_le_of_scaled D (D.size.ψ_le x hx hx)
    · rwa [norm_zero]
  have hcut (V : Config N (nn h m (k + 1) 0)) :
      SequenceOperators.QpStep h m (k + 1) 0 V D.F.ψ z =
        blockAvg V l (up h m (k + 1) 0 z) h := by
    rw [SequenceOperators.QpStep_apply, blockAvg, blockAvg]
    refine congrArg _ (sum_congr rfl fun x _ ↦ ?_)
    simp only [l, ite_eq_left (Data.block_mem_X hz x)]
  have hnA : ‖((grid h m (k + 1)).spacing 0 : ℂ) • D.A‖ =
      (grid h m (k + 1)).spacing 0 * ‖D.A‖ := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg ha.le]
  have hη : (grid h m (k + 1)).spacing 0 * ‖D.A‖ ≤ 4 * c := by
    refine (mul_le_mul_of_nonneg_right ((grid h m (k + 1)).spacing_monotone
      (Nat.zero_le (D.j + 1))) (norm_nonneg _)).trans (D.move.trans (D.ρ_le.trans ?_))
    linarith
  have h₁ := Hψ 0 D.U D.gauge.gauge (four_mul_add_four_le_fine h m k) (up h m (k + 1) 0 z)
    (4 * c) (4 * c) (by positivity) (by positivity) (by linarith) (by linarith)
    (D.plaqBoundHS hz 0) (((grid h m (k + 1)).spacing 0 : ℂ) • D.A) 0
    (fun ρ x _ ↦ (Form1.norm_apply_le _ ρ x).trans (hnA.trans_le hη))
    (fun ρ x _ ↦ by simpa using hc.le) l
  rw [AverageHolo.moveC_zero, ← RetainedSmallField.SignedPerm.expMul_eq_moveC, sub_zero] at h₁
  constructor
  · change ‖SequenceOperators.QpStep h m (k + 1) 0 D.moved D.F.ψ z‖ ≤ M
    rw [hcut]
    exact norm_blockAvg_le (fun x ↦ (Ht hc (hcd.trans (min_le_right _ _)) D z hz x).2)
      fun x ↦ (norm_le_pi_norm l _).trans hl
  · change ‖SequenceOperators.QpStep h m (k + 1) 0 D.moved D.F.ψ z -
      SequenceOperators.QpStep h m (k + 1) 0 D.U D.F.ψ z‖ ≤ _
    rw [hcut, hcut]
    refine h₁.trans ?_
    gcongr
    exact (norm_restrictF_le _ _).trans_eq hnA

/-- **The sizes of `K_Δ` and `ψ_Δ`** (Supplement `lem:change-of-base`(iii), the forms): at the
sites which the second entry reads, `a_j²‖K_Δ‖` and `a_j²‖ψ_Δ‖` are at most
`C (a₀ / a_j) ϱ γ`. -/
theorem exists_defect_size [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ)
    [NeZero h] :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ {c β : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c), ∀ z ∈ D.nbhd,
        (∀ μ ν, (grid h m k).spacing D.j ^ 2 * ‖D.defect.K μ ν z‖ ≤
          C * ((grid h m k).spacing 0 / (grid h m k).spacing D.j) * D.ρ * D.γ) ∧
        (grid h m k).spacing D.j ^ 2 * ‖D.defect.ψ z‖ ≤
          C * ((grid h m k).spacing 0 / (grid h m k).spacing D.j) * D.ρ * D.γ := by
  obtain ⟨d₁, C₁, hd₁, hC₁, Hv⟩ := exists_average_nbhd G hG h
  obtain ⟨d₂, C₂, hd₂, hC₂, Hψ⟩ := exists_norm_averageForms_ψ_sub_le G hG h
  refine ⟨min d₁ d₂, 2 * C₁ + (8 * (2 * h + 1 : ℕ) + C₂), by positivity, by positivity, ?_⟩
  intro c β hc hcd m k _ D z hz
  obtain ⟨hvG, hv, -⟩ := Hv hc (hcd.trans (min_le_left _ _)) D z hz
  have ha := (grid h m (k + 1)).spacing_pos 0
  have hj := (grid h m k).spacing_pos D.j
  have hγ := D.γ_nonneg
  have key {X Y : Mat} {q : ℝ} (hq : q ≤ 8 * (2 * h + 1 : ℕ) + C₂)
      (H : ‖X‖ ≤ D.γ / (grid h m k).spacing D.j ^ 2 ∧ ‖X - Y‖ ≤
        q * ((grid h m (k + 1)).spacing 0 * ‖D.A‖) * (D.γ / (grid h m k).spacing D.j ^ 2)) :
      (grid h m k).spacing D.j ^ 2 * ‖Ad (D.v z)⁻¹ X - Y‖ ≤
        (2 * C₁ + (8 * (2 * h + 1 : ℕ) + C₂)) *
          ((grid h m k).spacing 0 / (grid h m k).spacing D.j) * D.ρ * D.γ := by
    calc _ ≤ (grid h m k).spacing D.j ^ 2 *
          (2 * (C₁ * (grid h m (k + 1)).spacing 0 * ‖D.A‖) *
              (D.γ / (grid h m k).spacing D.j ^ 2) +
            (8 * (2 * h + 1 : ℕ) + C₂) * ((grid h m (k + 1)).spacing 0 * ‖D.A‖) *
              (D.γ / (grid h m k).spacing D.j ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ((norm_Ad_inv_sub_le (G.unitary _ hvG) X Y).trans
            (add_le_add ?_ (H.2.trans (by gcongr)))) (by positivity)
          exact mul_le_mul (by linarith) H.1 (norm_nonneg _) (by positivity)
      _ = (2 * C₁ + (8 * (2 * h + 1 : ℕ) + C₂)) *
          ((grid h m (k + 1)).spacing 0 * ‖D.A‖) * D.γ := by field_simp
      _ ≤ (2 * C₁ + (8 * (2 * h + 1 : ℕ) + C₂)) *
          ((grid h m k).spacing 0 / (grid h m k).spacing D.j * D.ρ) * D.γ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left D.spacing_mul_norm_A_le (by positivity)) hγ
      _ = _ := by ring
  exact ⟨fun μ ν ↦ key (le_add_of_nonneg_right hC₂) (norm_averageForms_K_sub_le D hz μ ν),
    key (le_add_of_nonneg_left (by positivity)) (Hψ hc (hcd.trans (min_le_right _ _)) D z hz)⟩

/-- **The values of `K_Δ` and `ψ_Δ`** (Supplement `lem:change-of-base`(iii), the forms) are in
`𝔤ᶜ`, and `K_Δ` is a `2`-form; the forms at the old base have their values in `𝔤ᶜ`. -/
theorem exists_defect_mem [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ)
    [NeZero h] :
    ∃ d : ℝ, 0 < d ∧ ∀ {c β : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c), ∀ z ∈ D.nbhd,
        (∀ μ ν, D.based.K μ ν z ∈ G.lieC ∧ D.defect.K μ ν z ∈ G.lieC ∧
          D.defect.K ν μ z = -D.defect.K μ ν z) ∧
        D.based.ψ z ∈ G.lieC ∧ D.defect.ψ z ∈ G.lieC := by
  obtain ⟨d₁, C₁, hd₁, hC₁, Hv⟩ := exists_average_nbhd G hG h
  obtain ⟨d₃, hd₃, Ht⟩ := exists_trans_mem G hG h
  have hGL := GaugeGroup.lieInput_of_isClosed hG
  refine ⟨min d₁ d₃, by positivity, ?_⟩
  intro c β hc hcd m k _ D z hz
  have hv := (Hv hc (hcd.trans (min_le_left _ _)) D z hz).1
  have hT := Ht hc (hcd.trans (min_le_right _ _)) D z hz
  have hKm {V : Config N (nn h m (k + 1) 0)} (hV : IsGField G V) (μ ν : Fin 4) :
      Q2step h m (k + 1) 0 V D.F.K μ ν z ∈ G.lieC :=
    Q2step_mem_lieC hGL hV fun x a ha b hb ↦
      D.forms.K_mem _ _ _ (Data.square_subset_X hz μ ν x ha hb)
  have hKs (V : Config N (nn h m (k + 1) 0)) (μ ν : Fin 4) :
      Q2step h m (k + 1) 0 V D.F.K ν μ z = -Q2step h m (k + 1) 0 V D.F.K μ ν z :=
    Q2step_swap fun x a ha b hb ↦
      D.forms.K_antisymm _ _ _ (Data.square_subset_X hz μ ν x ha hb)
  have hψm {V : Config N (nn h m (k + 1) 0)}
      (hV : ∀ x, trans V (up h m (k + 1) 0 z) h x ∈ G.carrier) :
      SequenceOperators.QpStep h m (k + 1) 0 V D.F.ψ z ∈ G.lieC :=
    blockAvg_mem_lieC hGL hV fun x ↦ D.forms.ψ_mem _ (Data.block_mem_X hz x)
  have hKb (μ ν : Fin 4) : D.based.K μ ν z ∈ G.lieC :=
    G.Ad_mem_lieC_of_mem_carrier (G.carrier.inv_mem hv) (hKm D.isGField_moved μ ν)
  have hψb : D.based.ψ z ∈ G.lieC :=
    G.Ad_mem_lieC_of_mem_carrier (G.carrier.inv_mem hv) (hψm fun x ↦ (hT x).2)
  refine ⟨fun μ ν ↦ ⟨hKb μ ν, (G.lieCSubmodule hGL).sub_mem (hKb μ ν) (hKm D.gauge μ ν), ?_⟩, hψb,
    (G.lieCSubmodule hGL).sub_mem hψb (hψm fun x ↦ (hT x).1)⟩
  change Ad (D.v z)⁻¹ (Q2step h m (k + 1) 0 D.moved D.F.K ν μ z) -
      Q2step h m (k + 1) 0 D.U D.F.K ν μ z =
    -(Ad (D.v z)⁻¹ (Q2step h m (k + 1) 0 D.moved D.F.K μ ν z) -
      Q2step h m (k + 1) 0 D.U D.F.K μ ν z)
  rw [hKs D.moved μ ν, hKs D.U μ ν, Ad_neg]
  abel

end ChangeOfBase

end WilsonLoop

end CoreLean
