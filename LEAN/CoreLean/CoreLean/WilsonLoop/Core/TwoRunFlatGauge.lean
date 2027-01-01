module

public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunFineBase
import CoreLean.WilsonLoop.Core.AxialBall
import CoreLean.WilsonLoop.Core.ChangeOfBaseCoarseMove
import CoreLean.WilsonLoop.Core.CurrentDataOscillation
import CoreLean.WilsonLoop.Core.FlatNumbers
import CoreLean.WilsonLoop.Core.RegularAverageField
import CoreLean.WilsonLoop.Core.TwoRunFirstAverageRegion
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunWeightCutoff

/-!
# One flat gauge of a box for both runs, and the neighbouring fields

In the proof of Supplement `prop:two-run-gradients` the fields of the two runs are compared at
neighbouring bonds in a *flat* gauge: a gauge transformation `u` of the sites of `T^{(-1)}` with
values in `G` in which `U^B` is within `C α a_{-1}/a_n` of `1` on a box.  The same `u`, read at the
centres of the blocks, is then a gauge transformation of `T^{(0)}` in which `Ũ = M(U^B)` is within
`C α a_0/a_n` of `1`, and in this gauge `Q₁X` at a bond `c` of `T^{(0)}` differs from `X` at the
parallel bonds of `T^{(-1)}` near `c` by `O(a_0/a_n)`, for every `1`-form `X` of run B.

## Main definitions

* `WilsonLoop.TwoRunStep.fineBase`: the site of run B at a site of run A, for the shift of a step.
* `WilsonLoop.TwoRunStep.IsFlatGauge`: the flat gauge on a ball, for both lattices.

## Main statements

* `WilsonLoop.exists_gauge_siteBox_of_plaqBoundHS`: the axial gauge of a ball, for a
  configuration with small plaquettes there.
* `WilsonLoop.exists_norm_Ad_Qstep_sub_AdF1_le`: one step of the linear average against the
  neighbouring values, in a gauge in which the links near the bond are near `1`.
* `WilsonLoop.TwoRunStep.norm_quadA_gauge_sub_one_le`: `Ũ` in a gauge in which `U^B` is near `1`.
* `WilsonLoop.TwoRunStep.exists_isFlatGauge`: a flat gauge on the ball of radius `3a_n` about every
  site of run A within `4a_n` of `Z(σ)`.
* `WilsonLoop.TwoRunStep.exists_fieldMap_sub_le_of_isFlatGauge`: the comparison
  `eq:neighbouring-fields` of `Q₁X` and `X`.
* `WilsonLoop.TwoRunStep.exists_norm_Dfw_fieldMap_le_of_isFlatGauge`: the bound of `∇_Ũ Q₁X` in
  `eq:neighbouring-fields`.

## Implementation notes

* The source takes a gauge for each bond `c`, on the sites within `13a_0` of it.  Here one gauge
  serves a ball of radius `3a_n`, which contains these sites for all bonds near its centre.
* The two terms of `eq:neighbouring-fields` are bounded in two theorems.  In both the norms of `X`
  and `∇X` enter in the units of `a_n`, as `a_n ‖X‖ + a_n² ‖∇_{U^B} X‖ ≤ r`.

## References

Supplement `prop:two-run-gradients`, `eq:neighbouring-fields`, `lem:average-square`,
`def:two-run-step`. Core `prop:relative-average`(v), (vii), `prop:regular-averages`(i).
-/

public section

open scoped Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkFamilies PairConcrete
  LatticePaths Transports BlockHolonomies RelativeAverage RegularAverages Blocks LatticeKappa

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The axial gauge of a ball -/

/-- **The axial gauge of a ball** (Supplement `lem:curl-average`, proof): a configuration with
values in `G` whose plaquettes in the ball of radius `ρ` about `c` are at most `ω` has a gauge
transform within `6ρ√N ω` of `1` on the bonds of the ball. -/
theorem exists_gauge_siteBox_of_plaqBoundHS [NeZero N] {n : ℕ} [NeZero n] {c : Site n} {ρ : ℕ}
    (hn : 2 * ρ + 1 < n) {U : Config N n} (hU : IsGField G U) {ω : ℝ}
    (hP : PlaqBoundHS U (siteBox c ρ) ω) :
    ∃ u : Site n → GLN, (∀ z, u z ∈ G.carrier) ∧ ∀ b ∈ bondsIn (siteBox c ρ),
      ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ 6 * ρ * (Real.sqrt N * ω) := by
  let V : GField G n := fun μ x ↦ ⟨U μ x, hU μ x⟩
  obtain ⟨u, hu⟩ := exists_gauge_siteBox hn V (η := ω) fun p hp ↦ by
    have hc := (mem_plaquettesIn.1 hp).2
    rw [coe_plaqDev]
    exact hP p.2.1 p.2.2 p.1 ⟨hc (by simp [plaqCorners]), hc (by simp [plaqCorners]),
      hc (by simp [plaqCorners]), hc (by simp [plaqCorners])⟩
  refine ⟨fun z ↦ u z, fun z ↦ (u z).2, fun b hb ↦ ?_⟩
  obtain ⟨h₀, h₁⟩ := mem_bondsIn.1 hb
  exact hu b.1 b.2 h₀ h₁

/-! ### One step of the linear average in a gauge -/

/-- **The oscillation of a function near a site**: if `f` changes by at most `c` along every bond of
the ball of radius `r` about `y`, then `‖f z - f y‖ ≤ 4 r c` in this ball. -/
private theorem norm_sub_le_of_siteBox {n : ℕ} [NeZero n] {f : Site n → Mat} {y z : Site n}
    {r : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ l, ∀ w ∈ siteBox y r, w + unit n l ∈ siteBox y r → ‖f (w + unit n l) - f w‖ ≤ c)
    (hz : z ∈ siteBox y r) : ‖f z - f y‖ ≤ 4 * r * c := by
  obtain ⟨γ, hγ⟩ := exists_shortest y z
  rw [mem_siteBox] at hz
  have h := norm_pend_sub_le (W := (siteBox y r : Set (Site n))) hf γ y hγ.1 fun b hb ↦
    ⟨mem_siteBox.2 ((hγ.dinf_le hb).1.trans hz), mem_siteBox.2 ((hγ.dinf_le hb).2.trans hz)⟩
  rw [hγ.2.1, hγ.2.2] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hc)
  rw [Transports.d1_comm]
  exact_mod_cast (d1_le_four_dinf' z y).trans (Nat.mul_le_mul_left 4 hz)

/-- **Free and covariant first differences in a gauge**: in a gauge `u` in which a link `U(w, l)` is
near `1`, the difference of `Ad_u A_κ` along this bond has the size `a ‖∇_U A_κ‖` up to
`2 ‖U^u(w, l) - 1‖ ‖A_κ(w + e_l)‖`. -/
private theorem abs_norm_AdF1_sub_sub_le {n : ℕ} {U : Config N n} {u : Site n → GLN}
    (hu : ∀ z, u z ∈ G.carrier) {a : ℝ} (ha : 0 < a) (A : Form1 N n) (κ l : Fin 4) {w : Site n}
    (hW : U.gauge u l w ∈ G.carrier) :
    |‖AdF1 u A κ (w + unit _ l) - AdF1 u A κ w‖ - a * ‖Dfw (a : ℂ) U l (A κ) w‖| ≤
      2 * ‖(U.gauge u l w : Mat) - 1‖ * ‖A κ (w + unit _ l)‖ := by
  have e : Ad (U.gauge u l w) (AdF1 u A κ (w + unit _ l)) - AdF1 u A κ w =
      Ad (u w) ((a : ℂ) • Dfw (a : ℂ) U l (A κ) w) := by
    rw [Dfw, smul_inv_smul₀ (by exact_mod_cast ha.ne')]
    simp only [AdF1, Config.gauge, Ad_sub, ← Ad_mul, inv_mul_cancel_right]
  have e₁ : a * ‖Dfw (a : ℂ) U l (A κ) w‖ =
      ‖Ad (U.gauge u l w) (AdF1 u A κ (w + unit _ l)) - AdF1 u A κ w‖ := by
    rw [e, G.opNorm_Ad (hu w), norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h := norm_Ad_sub_le_of_isU (G.unitary _ hW) (AdF1 u A κ (w + unit _ l))
  rw [AdF1, G.opNorm_Ad (hu _), ← AdF1, norm_sub_rev] at h
  rw [e₁]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rwa [sub_sub_sub_cancel_right]

/-- **One step of the linear average against the neighbouring values** (Supplement
`eq:neighbouring-fields`, one step between two lattices): let `c = (y, κ)` be a bond of the coarse
lattice, and let `u` be a gauge transformation with values in `G` such that the links of `U^u` are
within `ε` of `1` on the ball of radius `r ≥ 3L` about the centre `Ly`.  If `‖A‖ ≤ M` and
`‖∇_U A_κ‖ ≤ q` on this ball, on the lattice of spacing `a`, then `Ad_{u(Ly)} (Q(U)A)(c)` is within
`C ε M + 4 (r + 3h + 1) (a q + 2 ε M)` of `Ad_{u(z)} A_κ(z)` for every `z` of the ball. -/
theorem exists_norm_Ad_Qstep_sub_AdF1_le [NeZero N] (G : GaugeGroup N) (h : ℕ) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)} {u : Site (nn h m k j) → GLN} {A : Form1 N (nn h m k j)}
        {a ε M q : ℝ} {r : ℕ} {κ : Fin 4} {y : Site (nn h m k (j + 1))},
      0 < a → 0 ≤ ε → ε ≤ d → 3 * (2 * h + 1) ≤ r → IsGField G U → (∀ z, u z ∈ G.carrier) →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) r), ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε) →
      (∀ ρ, ∀ z ∈ siteBox (up h m k j y) r, ‖A ρ z‖ ≤ M) →
      (∀ l, ∀ z ∈ siteBox (up h m k j y) r, ‖Dfw (a : ℂ) U l (A κ) z‖ ≤ q) →
      ∀ z ∈ siteBox (up h m k j y) r,
        ‖Ad (u (up h m k j y)) (Qstep h m k j U A κ y) - AdF1 u A κ z‖ ≤
          C * ε * M + 4 * (r + (3 * h + 1)) * (a * q + 2 * ε * M) := by
  obtain ⟨d, C, hd, hC, H⟩ := exists_norm_Ad_Qstep_sub_le G h
  refine ⟨d, C, hd, hC, ?_⟩
  intro m k j hj hn U u A a ε M q r κ y ha hε hεd hr hU hu hb hM hq z hz
  set y₀ := up h m k j y
  have hy₀ : y₀ ∈ siteBox y₀ r := mem_siteBox.2 (by simp)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM κ y₀ hy₀)
  have hq₀ : 0 ≤ q := (norm_nonneg _).trans (hq 0 y₀ hy₀)
  have hc : 0 ≤ a * q + 2 * ε * M := by positivity
  -- the free first differences of `Ad_u A`
  have hstep (l : Fin 4) (w : Site _) (hw : w ∈ siteBox y₀ r) (hw' : w + unit _ l ∈ siteBox y₀ r) :
      ‖AdF1 u A κ (w + unit _ l) - AdF1 u A κ w‖ ≤ a * q + 2 * ε * M := by
    have hW : U.gauge u l w ∈ G.carrier :=
      G.carrier.mul_mem (G.carrier.mul_mem (hu _) (hU l w)) (G.carrier.inv_mem (hu _))
    have h₁ := (abs_le.1 (abs_norm_AdF1_sub_sub_le hu ha A κ l hW)).2
    have h₂ : 2 * ‖(U.gauge u l w : Mat) - 1‖ * ‖A κ (w + unit _ l)‖ ≤ 2 * ε * M := by
      have := hb (l, w) (mem_bondsIn.2 ⟨hw, hw'⟩)
      have := hM κ _ hw'
      gcongr
    linarith [mul_le_mul_of_nonneg_left (hq l w hw) ha.le]
  have hosc {w : Site _} {r' : ℕ} (hr' : r' ≤ r) (hw : w ∈ siteBox y₀ r') :
      ‖AdF1 u A κ w - AdF1 u A κ y₀‖ ≤ 4 * r' * (a * q + 2 * ε * M) :=
    norm_sub_le_of_siteBox hc (fun l v hv hv' ↦ hstep l v (siteBox_mono _ hr' hv)
      (siteBox_mono _ hr' hv')) hw
  -- the form cut off outside the ball
  let B : Form1 N (nn h m k j) := fun ρ w ↦ if w ∈ siteBox y₀ r then A ρ w else 0
  have hB {ρ w} (hw : w ∈ siteBox y₀ r) : B ρ w = A ρ w := ite_eq_left hw
  have hbox {w} (hw : InBoxB y₀ h κ w) : w ∈ siteBox y₀ (3 * h + 1) :=
    mem_siteBox.2 (dinf_le_of_inBoxB_up hw)
  have e : Qstep h m k j U A κ y = Qstep h m k j U B κ y := by
    rw [Qstep_apply, Qstep_apply]
    exact Qlin_congr (by omega) (fun _ _ _ ↦ rfl) fun ρ w hw ↦
      (hB (siteBox_mono _ (by omega) (hbox hw.1))).symm
  have hreg {w} (hw : w ∈ Set.union (boxR y₀ (loD h) (hiD h κ κ))
      (boxR (cPlus y₀ κ h) (loD h) (hiD h κ κ))) : w ∈ (siteBox y₀ r : Set (Site _)) :=
    siteBox_mono _ hr (mem_siteBox_of_mem_boxR_union_cPlus hw)
  have key := H hj hn hε hεd hU hu hb (A := B) (M := M)
    (fun ρ w ↦ by
      by_cases hw : w ∈ siteBox y₀ r
      · exact (hB hw).symm ▸ hM ρ w hw
      · rwa [show B ρ w = 0 from ite_eq_right hw, norm_zero])
    (κ := κ) (y := y) (Z := AdF1 u A κ z)
    (K := 4 * (r + (3 * h + 1)) * (a * q + 2 * ε * M))
    (fun w hw ↦ hreg (Or.inl (regB_subset_boxR _ κ hw)))
    (fun w hw ↦ hreg (Or.inl (regB_cPlus_subset_boxR _ κ hw)))
    fun w hw ↦ by
      have h₁ := hosc (by omega) (hbox hw)
      have h₂ := hosc le_rfl hz
      rw [norm_sub_rev] at h₂
      rw [show AdF1 u B κ w = AdF1 u A κ w from
        congrArg (Ad (u w)) (hB (siteBox_mono _ (by omega) (hbox hw)))]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (AdF1 u A κ y₀) _).trans
        ((add_le_add h₁ h₂).trans_eq ?_)
      push_cast
      ring
  rwa [e]

namespace TwoRunStep

variable [NeZero N] {hG : G.LieInput} {ν : TwoRunNumbers}

/-! ### The sites of run A in the lattice of run B -/

/-- **The site of run B at a site of run A**: the map `SeqDom.IsLocalShift.fineBase` of the shift of
a step (Supplement `def:two-local-sequences`). -/
abbrev fineBase (T : TwoRunStep hG ν) (x : Site (SequenceAverages.N0 T.A)) :
    Site (SequenceAverages.N0 T.shift.fine) :=
  T.shift.fineBase x

section FineBase

variable (T : TwoRunStep hG ν)

theorem fineBase_cast (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)) :
    T.fineBase (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) =
      up (hS T.A) T.A.mT (T.A.k + 1) 0 y :=
  T.shift.fineBase_cast y

/-- The two sites are the same point of the torus. -/
theorem ef_fineBase (x : Site (SequenceAverages.N0 T.A)) :
    T.shift.fine.ef (T.fineBase x) = T.A.ef x :=
  T.shift.ef_fineBase x

/-- The neighbour of a site of run A is the next centre. -/
theorem fineBase_add_unit (x : Site (SequenceAverages.N0 T.A)) (κ : Fin 4) :
    T.fineBase (x + unit _ κ) = cPlus (T.fineBase x) κ (hS T.A) :=
  T.shift.fineBase_add_unit x κ

/-- The distance of a site of run B from a site of run A, in the spacing of run B. -/
theorem dist_fine_ef_ef (z : Site (SequenceAverages.N0 T.shift.fine))
    (x : Site (SequenceAverages.N0 T.A)) :
    dist (T.shift.fine.ef z) (T.A.ef x) = dinf z (T.fineBase x) * a0 T.shift.fine :=
  T.shift.dist_fine_ef_ef z x

/-- `Ũ` at a bond of run A is the average of `U^B` at the centres (Supplement
`def:two-run-step`(ii)). -/
theorem quadA_U_apply (κ : Fin 4) (x : Site (SequenceAverages.N0 T.A)) :
    T.quadA.U κ x = avgM T.quadB.U (T.fineBase x) κ (hS T.A) := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  rw [fineBase_cast, show T.quadA.U = (Mcfg (hS T.A) T.A.mT (T.A.k + 1) (fun _ ↦ True)
      (fun W ↦ LogM (W : Mat)) 0 T.quadB.U).cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) from rfl,
    Config.cast_apply_cast]
  exact Mcfg_LogM (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U κ y

/-- `a_n = L^{n+1} a_{-1}`. -/
theorem spacing_eq_pow_mul_a0_fine :
    T.spacing = (T.A.L : ℝ) ^ (T.n + 1) * a0 T.shift.fine :=
  (T.A.sp_shift T.n).symm

end FineBase

/-! ### The flat gauge -/

/-- **A flat gauge on the ball of radius `R` about `x₀`, for both runs** (Supplement
`prop:two-run-gradients`, proof, "We call a gauge ... flat"): a gauge transformation `u` of the
sites of run B with values in `G` such that `(U^B)^u` is within `δ a_{-1}/a_n` of `1` at the
bonds of `T^{(-1)}` which begin in the ball, and `Ũ`, in the gauge of the values of `u` at the sites
of run A, is in `G` and within `δ a_0/a_n` of `1` at the bonds of `T^{(0)}` which begin there. -/
structure IsFlatGauge (T : TwoRunStep hG ν) (x₀ : Site (SequenceAverages.N0 T.A)) (R δ : ℝ)
    (u : Site (SequenceAverages.N0 T.shift.fine) → GLN) : Prop where
  /-- `u` has values in `G`. -/
  mem : ∀ z, u z ∈ G.carrier
  /-- `‖U^B(b) - 1‖ ≤ δ a_{-1}/a_n` in the gauge `u`. -/
  fine : ∀ ρ z, dist (T.shift.fine.ef z) (T.A.ef x₀) ≤ R →
    ‖((T.quadB.U.gauge u) ρ z : Mat) - 1‖ ≤ δ * (a0 T.shift.fine / T.spacing)
  /-- `Ũ(c)` is in `G` and `‖Ũ(c) - 1‖ ≤ δ a_0/a_n` in the gauge `u`. -/
  coarse : ∀ ρ x, dist (T.A.ef x) (T.A.ef x₀) ≤ R →
    (T.quadA.U.gauge (u ∘ T.fineBase)) ρ x ∈ G.carrier ∧
    ‖((T.quadA.U.gauge (u ∘ T.fineBase)) ρ x : Mat) - 1‖ ≤ δ * (a0 T.A / T.spacing)

/-- The bound of a flat gauge is nonnegative on a ball which is not empty. -/
theorem IsFlatGauge.nonneg {T : TwoRunStep hG ν} {x₀ : Site (SequenceAverages.N0 T.A)} {R δ : ℝ}
    {u : Site (SequenceAverages.N0 T.shift.fine) → GLN} (h : T.IsFlatGauge x₀ R δ u)
    (hR : 0 ≤ R) : 0 ≤ δ :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.fine 0 (T.fineBase x₀) (by simpa using hR)))
    (div_pos (a0_pos _) T.spacing_pos)

/-- The ball of radius `3(L^{n+1} + L)` embeds in the torus of run B. -/
private theorem two_mul_radius_add_one_lt (T : TwoRunStep hG ν) :
    2 * (3 * (T.A.L ^ (T.n + 1) + T.A.L)) + 1 < SequenceAverages.N0 T.shift.fine := by
  have hL := T.twelve_le_L
  have h₀ : SequenceAverages.N0 T.shift.fine = 2 * T.A.L ^ (T.A.mT + (T.A.k + 1)) :=
    N0_eq T.shift.fine
  have h₁ : T.A.L ^ (T.n + 1) * T.A.L ≤ T.A.L ^ (T.A.mT + (T.A.k + 1)) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by have := T.n_le; have := T.A.one_le_mT; omega)
  have h₂ : T.A.L ≤ T.A.L ^ (T.n + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  rw [h₀]
  nlinarith

/-- **The averaged links in the gauge of the fine links** (Core `prop:relative-average`(v), as it is
used in Supplement `prop:two-run-gradients`): if the links of `U^B` are within `ε` of `1` in the
gauge `u` at the bonds within `3L` steps of run B from `x`, then `Ũ` is within `40 L ε` of `1` in
this gauge at the bonds of run A which begin at `x`. -/
theorem norm_quadA_gauge_sub_one_le (T : TwoRunStep hG ν)
    {u : Site (SequenceAverages.N0 T.shift.fine) → GLN} (hu : ∀ z, u z ∈ G.carrier) {ε : ℝ}
    (hε : 0 ≤ ε) (hε₁ : 1024 * (T.A.L * ε) ≤ 1) {x : Site (SequenceAverages.N0 T.A)}
    (hb : ∀ b ∈ bondsIn (siteBox (T.fineBase x) (3 * T.A.L)),
      ‖(T.quadB.U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε) (κ : Fin 4) :
    ‖((T.quadA.U.gauge (u ∘ T.fineBase)) κ x : Mat) - 1‖ ≤ 40 * (T.A.L * ε) := by
  have hL : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  have hLr : RetainedUnit.Lr (hS T.A) = (T.A.L : ℝ) := by rw [RetainedUnit.Lr, hL]
  rw [hL] at hb
  have hbox {z} (hz : z ∈ boxR (T.fineBase x) (loD (hS T.A)) (hiD (hS T.A) κ κ)) :
      z ∈ siteBox (T.fineBase x) (3 * (2 * hS T.A + 1)) :=
    mem_siteBox_of_mem_boxR_union_cPlus (ν := κ) (Or.inl hz)
  have hn : 4 * hS T.A + 2 ≤ SequenceAverages.N0 T.shift.fine :=
    four_mul_add_two_le_nn (hS T.A) T.A.mT (T.A.k + 1) 0 (Nat.succ_pos _)
  have key := norm_gauge_avgM_sub_one_le hn hε (by rwa [hLr, mul_assoc]) T.gauge hu hb
    (y := T.fineBase x) (κ := κ) (fun z hz ↦ hbox (regB_subset_boxR _ κ hz))
    (fun z hz ↦ hbox (regB_cPlus_subset_boxR _ κ hz))
  rwa [← T.quadA_U_apply, ← T.fineBase_add_unit, hLr] at key

/-- **The axial gauge near `Z(σ)`**: the ball of radius `3(a_n + a_0)` about a site within `4a_n` of
`Z(σ)` lies in `Y`, and `U^B` has a gauge transform within `24 √N α a_{-1}/a_n` of `1` on it. -/
private theorem IsParameter.exists_gauge_of_dist_zB {T : TwoRunStep hG ν}
    {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
    {s : Tor (ellT T.A.L T.A.mT) → ℂ} (hs : T.IsParameter Yc σ s)
    {x₀ : Site (SequenceAverages.N0 T.A)} {p : Tor (ellT T.A.L T.A.mT)} (hp : p ∈ T.zB Yc σ)
    (hd : dist (T.A.ef x₀) p ≤ 4 * T.spacing) :
    (∀ z ∈ siteBox (T.fineBase x₀) (3 * (T.A.L ^ (T.n + 1) + T.A.L)), T.shift.fine.ef z ∈ T.Y) ∧
    ∃ u : Site (SequenceAverages.N0 T.shift.fine) → GLN, (∀ z, u z ∈ G.carrier) ∧
      ∀ b ∈ bondsIn (siteBox (T.fineBase x₀) (3 * (T.A.L ^ (T.n + 1) + T.A.L))),
        ‖(T.quadB.U.gauge u b.1 b.2 : Mat) - 1‖ ≤
          24 * Real.sqrt N * T.α * (a0 T.shift.fine / T.spacing) := by
  have hα := T.α_nonneg
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  have ha₀ := T.a0_le_spacing_div_four
  set ρ : ℕ := 3 * (T.A.L ^ (T.n + 1) + T.A.L) with hρ
  have hρa : (ρ : ℝ) * a0 T.shift.fine ≤ 15 / 4 * T.spacing := by
    have : (ρ : ℝ) * a0 T.shift.fine = 3 * (T.spacing + a0 T.A) := by
      rw [hρ, T.spacing_eq_pow_mul_a0_fine, ← IsLocalShift.L_mul_a0_fine (s := T.shift)]
      push_cast
      ring
    linarith
  have hY : ∀ z ∈ siteBox (T.fineBase x₀) ρ, T.shift.fine.ef z ∈ T.Y := fun z hz ↦ by
    refine hs.fine_mem_of_dist_zB hp ((dist_triangle _ (T.A.ef x₀) _).trans ?_)
    have h₁ : (dinf z (T.fineBase x₀) : ℝ) ≤ ρ := by exact_mod_cast mem_siteBox.1 hz
    have h₂ := mul_le_mul_of_nonneg_right h₁ ha.le
    rw [T.dist_fine_ef_ef]
    linarith
  obtain ⟨u, hu, hb⟩ := exists_gauge_siteBox_of_plaqBoundHS T.two_mul_radius_add_one_lt T.gauge
    (T.curvature.mono hY le_rfl)
  refine ⟨hY, u, hu, fun b hb₀ ↦ (hb b hb₀).trans ?_⟩
  have h₁ : (ρ : ℝ) * (a0 T.shift.fine / T.spacing) ≤ 4 := by
    rw [← mul_div_assoc, div_le_iff₀ ht]
    linarith
  calc 6 * ρ * (Real.sqrt N * (T.α * (a0 T.shift.fine / T.spacing) ^ 2)) =
      6 * (ρ * (a0 T.shift.fine / T.spacing)) *
        (Real.sqrt N * T.α * (a0 T.shift.fine / T.spacing)) := by ring
    _ ≤ 6 * 4 * (Real.sqrt N * T.α * (a0 T.shift.fine / T.spacing)) := by gcongr
    _ = _ := by ring

variable (hG ν) in
/-- **The flat gauge** (Supplement `prop:two-run-gradients`, proof, "We call a gauge ... flat"): for
`α ≤ c` there is, about every site `x₀` of run A within `4a_n` of `Z(σ)`, a gauge transformation
which is flat on the ball of radius `3a_n` for both runs, with the constant `C α`.  It is the axial
gauge of a ball, which the bound of the plaquettes in `Y` provides; the bound of `Ũ` is that of an
average of links near `1`. -/
theorem exists_isFlatGauge (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ x₀, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x₀) p ≤ 4 * T.spacing) →
        ∃ u, T.IsFlatGauge x₀ (3 * T.spacing) (C * T.α) u := by
  obtain ⟨c₁, hc₁, HG⟩ : ∃ c₁ > 0, ∀ T : TwoRunStep hG ν, T.α ≤ c₁ → T.HasSmallPlaquettes hGc :=
    ⟨_, averageThreshold_pos G hGc ν.L, fun T ↦ T.hasSmallPlaquettes_of_α_le⟩
  refine ⟨min c₁ (1 / (1024 * (24 * (Real.sqrt N + 1)))), by positivity, 960 * Real.sqrt N,
    by positivity, fun T hT Yc σ s hs x₀ ⟨p, hp, hd⟩ ↦ ?_⟩
  obtain ⟨hT₁, hT₂⟩ := le_min_iff.1 hT
  rw [le_div_iff₀ (by positivity)] at hT₂
  have hα := T.α_nonneg
  have hN := Real.sqrt_nonneg (N : ℝ)
  have ha := a0_pos T.shift.fine
  have ha₀ := a0_pos T.A
  have ht := T.spacing_pos
  have hL : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  obtain ⟨hY, u, hu, hb⟩ := hs.exists_gauge_of_dist_zB hp hd
  -- a site within `3a_n` of `x₀`, in the steps of run B
  have hnear {z} (hz : dist (T.shift.fine.ef z) (T.A.ef x₀) ≤ 3 * T.spacing) :
      dinf z (T.fineBase x₀) ≤ 3 * T.A.L ^ (T.n + 1) := by
    rw [T.dist_fine_ef_ef, T.spacing_eq_pow_mul_a0_fine, ← mul_assoc,
      mul_le_mul_iff_left₀ ha] at hz
    exact_mod_cast hz
  refine ⟨u, hu, fun κ z hz ↦ ?_, fun κ x hx ↦ ?_⟩
  · have h₀ := hnear hz
    have h₁ : dinf (z + unit _ κ) (T.fineBase x₀) ≤ 3 * (T.A.L ^ (T.n + 1) + T.A.L) := by
      have := dinf_triangle (z + unit _ κ) z (T.fineBase x₀)
      have := dinf_add_unit z κ
      omega
    refine (hb (κ, z) (mem_bondsIn.2 ⟨mem_siteBox.2 (h₀.trans (by omega)),
      mem_siteBox.2 h₁⟩)).trans ?_
    gcongr
    norm_num
  · have h₀ := hnear (z := T.fineBase x) (by rwa [ef_fineBase])
    have hball {z} (hz : z ∈ siteBox (T.fineBase x) (3 * T.A.L)) :
        z ∈ siteBox (T.fineBase x₀) (3 * (T.A.L ^ (T.n + 1) + T.A.L)) := by
      have h₁ := mem_siteBox.1 hz
      exact mem_siteBox.2 ((dinf_triangle _ (T.fineBase x) _).trans (by omega))
    have hmem : T.quadA.U κ x ∈ G.carrier := by
      obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
      rw [fineBase_cast] at hball
      refine (HG T hT₁).quadA_mem_carrier_of_boxR κ y fun z hz ↦ hY z (hball ?_)
      rw [hL]
      exact mem_siteBox_of_mem_boxR_union_cPlus (ν := κ) (Or.inl hz)
    refine ⟨G.carrier.mul_mem (G.carrier.mul_mem (hu _) hmem) (G.carrier.inv_mem (hu _)), ?_⟩
    have hLε : (T.A.L : ℝ) * (24 * Real.sqrt N * T.α * (a0 T.shift.fine / T.spacing)) =
        24 * Real.sqrt N * T.α * (a0 T.A / T.spacing) := by
      rw [← IsLocalShift.L_mul_a0_fine (s := T.shift)]
      ring
    have hq : a0 T.A / T.spacing ≤ 1 :=
      (div_le_one ht).2 (by linarith [T.a0_le_spacing_div_four])
    have hsmall : 24 * Real.sqrt N * T.α * (a0 T.A / T.spacing) ≤ 24 * Real.sqrt N * T.α :=
      mul_le_of_le_one_right (by positivity) hq
    refine (T.norm_quadA_gauge_sub_one_le hu (by positivity) (by rw [hLε]; nlinarith)
      (fun b hb₀ ↦ hb b ?_) κ).trans_eq (by rw [hLε]; ring)
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb₀
    exact mem_bondsIn.2 ⟨hball h₁, hball h₂⟩

/-! ### The neighbouring fields -/

variable (hG ν) in
/-- The comparison `exists_fieldMap_sub_le_of_isFlatGauge` with the sites which it reads, those
within `10a_0` of `x`. -/
private theorem exists_fieldMap_sub_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (x₀ : Site (SequenceAverages.N0 T.A))
      {R δ : ℝ} {u : Site (SequenceAverages.N0 T.shift.fine) → GLN},
      T.IsFlatGauge x₀ R δ u → δ ≤ c →
      ∀ (X : Form1 N (SequenceAverages.N0 T.shift.fine)) {r : ℝ}
        (x : Site (SequenceAverages.N0 T.A)),
        dist (T.A.ef x) (T.A.ef x₀) + 10 * a0 T.A ≤ R →
        (∀ κ κ' z, dist (T.shift.fine.ef z) (T.A.ef x) ≤ 10 * a0 T.A →
          T.spacing * ‖X κ z‖ +
            T.spacing ^ 2 * ‖Dfw (aC T.shift.fine) T.quadB.U κ' (X κ) z‖ ≤ r) →
        ∀ κ z, dist (T.shift.fine.ef z) (T.A.ef x) ≤ 10 * a0 T.A →
          T.spacing * ‖AdF1 (u ∘ T.fineBase) (T.shift.fieldMap T.quadB.U X) κ x -
            AdF1 u X κ z‖ ≤ C * r * (a0 T.A / T.spacing) := by
  obtain ⟨d, C, hd, hC, H⟩ := exists_norm_Ad_Qstep_sub_AdF1_le G ((ν.L - 1) / 2)
  refine ⟨d, hd, C * d + 48 * (1 + 2 * d), by positivity, ?_⟩
  intro T x₀ R δ u hflat hδ X r x hR hX κ z hz
  rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at H
  have ha := a0_pos T.shift.fine
  have ha₀ := a0_pos T.A
  have ht := T.spacing_pos
  have hLa : (T.A.L : ℝ) * a0 T.shift.fine = a0 T.A := IsLocalShift.L_mul_a0_fine
  have hL₀ : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  have hL₁ := T.twelve_le_L
  have hδ₀ : 0 ≤ δ := hflat.nonneg (by linarith [dist_nonneg (x := T.A.ef x) (y := T.A.ef x₀)])
  have hr : 0 ≤ r := (by positivity : (0 : ℝ) ≤ _).trans
    (hX κ κ (T.fineBase x) (by rw [ef_fineBase, dist_self]; positivity))
  have hball {w} : w ∈ siteBox (T.fineBase x) (10 * T.A.L) ↔
      dist (T.shift.fine.ef w) (T.A.ef x) ≤ 10 * a0 T.A := by
    rw [mem_siteBox, T.dist_fine_ef_ef, ← hLa, ← mul_assoc, mul_le_mul_iff_left₀ ha]
    exact_mod_cast Iff.rfl
  have hX' (i l : Fin 4) {w} (hw : w ∈ siteBox (T.fineBase x) (10 * T.A.L)) :=
    hX i l w ((hball.1 hw).trans (by linarith))
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  simp only [fineBase_cast] at hball hX'
  set a := a0 T.shift.fine
  set t := T.spacing
  have hq : a / t ≤ 1 := (div_le_one ht).2 T.a0_fine_le_spacing
  have key := H (Nat.succ_pos T.A.k)
    (four_mul_add_four_le_nn (by omega) T.A.one_le_mT (Nat.succ_pos _))
    (U := T.quadB.U) (u := u) (A := X) (ε := δ * (a / t)) (M := r / t) (q := r / t ^ 2)
    (r := 10 * T.A.L) (κ := κ) (y := y) ha (by positivity)
    ((mul_le_of_le_one_right hδ₀ hq).trans hδ) (by omega) T.gauge hflat.mem
    (fun b hb ↦ hflat.fine b.1 b.2 ((dist_triangle _ _ _).trans
      ((add_le_add_left (hball.1 (mem_bondsIn.1 hb).1) _).trans (by linarith))))
    (fun i w hw ↦ (le_div_iff₀' ht).2 ((le_add_of_nonneg_right (by positivity)).trans (hX' i i hw)))
    (fun l w hw ↦ (le_div_iff₀' (by positivity)).2
      ((le_add_of_nonneg_left (by positivity)).trans (hX' κ l hw)))
    z (hball.2 hz)
  have e : AdF1 (u ∘ T.fineBase) (T.shift.fieldMap T.quadB.U X) κ
      (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) =
      Ad (u (up (hS T.A) T.A.mT (T.A.k + 1) 0 y))
        (Qstep (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U X κ y) := by
    rw [AdF1, Function.comp_apply, fineBase_cast]
    exact congrArg _ (T.shift.firstQ_apply_cast T.quadB.U X κ y)
  rw [e]
  have h₁ : ((10 * T.A.L : ℕ) : ℝ) + (3 * hS T.A + 1) ≤ 12 * T.A.L := by
    exact_mod_cast (by omega : 10 * T.A.L + (3 * hS T.A + 1) ≤ 12 * T.A.L)
  have h₂ : a ≤ a0 T.A := by
    rw [← hLa]
    exact le_mul_of_one_le_left ha.le (by exact_mod_cast T.A.Lpos)
  calc t * _ ≤ t * (C * (δ * (a / t)) * (r / t) +
        4 * (12 * T.A.L) * (a * (r / t ^ 2) + 2 * (δ * (a / t)) * (r / t))) := by
        refine mul_le_mul_of_nonneg_left (key.trans ?_) ht.le
        gcongr
    _ = C * δ * r * (a / t) + 48 * (1 + 2 * δ) * r * (a0 T.A / t) := by
        rw [← hLa]
        field_simp
        ring
    _ ≤ C * d * r * (a0 T.A / t) + 48 * (1 + 2 * d) * r * (a0 T.A / t) := by gcongr
    _ = _ := by ring

variable (hG ν) in
/-- **The neighbouring fields** (Supplement `eq:neighbouring-fields`, the first term): let `u` be a
flat gauge with the constant `δ ≤ c`, and let `X` be a `1`-form of run B with
`a_n ‖X‖ + a_n² ‖∇_{U^B} X‖ ≤ r` within `13a_0` of a site `x` of run A.  Then in the gauge `u`
the values of `Q₁X` at the bonds of run A which begin at `x` are within
`C (r/a_n)(a_0/a_n)` of those of `X` at the parallel bonds of run B which begin within `10a_0` of
`x`. -/
theorem exists_fieldMap_sub_le_of_isFlatGauge :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (x₀ : Site (SequenceAverages.N0 T.A))
      {R δ : ℝ} {u : Site (SequenceAverages.N0 T.shift.fine) → GLN},
      T.IsFlatGauge x₀ R δ u → δ ≤ c →
      ∀ (X : Form1 N (SequenceAverages.N0 T.shift.fine)) {r : ℝ}
        (x : Site (SequenceAverages.N0 T.A)),
        dist (T.A.ef x) (T.A.ef x₀) + 13 * a0 T.A ≤ R →
        (∀ κ κ' z, dist (T.shift.fine.ef z) (T.A.ef x) ≤ 13 * a0 T.A →
          T.spacing * ‖X κ z‖ +
            T.spacing ^ 2 * ‖Dfw (aC T.shift.fine) T.quadB.U κ' (X κ) z‖ ≤ r) →
        ∀ κ z, dist (T.shift.fine.ef z) (T.A.ef x) ≤ 10 * a0 T.A →
          T.spacing * ‖AdF1 (u ∘ T.fineBase) (T.shift.fieldMap T.quadB.U X) κ x -
            AdF1 u X κ z‖ ≤ C * r * (a0 T.A / T.spacing) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_fieldMap_sub_le hG ν
  refine ⟨c, hc, C, hC, fun T x₀ R δ u hu hδ X r x hR hX ↦ ?_⟩
  have ha := a0_pos T.A
  exact H T x₀ hu hδ X x (by linarith) fun κ κ' z hz ↦ hX κ κ' z (by linarith)

variable (hG ν) in
/-- **The first differences of the averaged field** (Supplement `eq:neighbouring-fields`, the second
term): under the hypotheses of `exists_fieldMap_sub_le_of_isFlatGauge`, the covariant differences of
`Q₁X` along the bonds of run A which begin at `x` satisfy
`a_0 ‖(∇_Ũ Q₁X)(c)‖ ≤ C (r/a_n)(a_0/a_n)`.  The left side does not depend on the gauge. -/
theorem exists_norm_Dfw_fieldMap_le_of_isFlatGauge :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (x₀ : Site (SequenceAverages.N0 T.A))
      {R δ : ℝ} {u : Site (SequenceAverages.N0 T.shift.fine) → GLN},
      T.IsFlatGauge x₀ R δ u → δ ≤ c →
      ∀ (X : Form1 N (SequenceAverages.N0 T.shift.fine)) {r : ℝ}
        (x : Site (SequenceAverages.N0 T.A)),
        dist (T.A.ef x) (T.A.ef x₀) + 13 * a0 T.A ≤ R →
        (∀ κ κ' z, dist (T.shift.fine.ef z) (T.A.ef x) ≤ 13 * a0 T.A →
          T.spacing * ‖X κ z‖ +
            T.spacing ^ 2 * ‖Dfw (aC T.shift.fine) T.quadB.U κ' (X κ) z‖ ≤ r) →
        ∀ κ l, T.spacing * (a0 T.A *
            ‖Dfw (aC T.A) T.quadA.U l (T.shift.fieldMap T.quadB.U X κ) x‖) ≤
          C * r * (a0 T.A / T.spacing) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_fieldMap_sub_le hG ν
  refine ⟨c, hc, 2 * C + 2 * c * (1 + C), by positivity, ?_⟩
  intro T x₀ R δ u hu hδ X r x hR hX κ l
  have ha := a0_pos T.A
  have ht := T.spacing_pos
  have hq : a0 T.A / T.spacing ≤ 1 := (div_le_one ht).2 (by linarith [T.a0_le_spacing_div_four])
  have he := WalkFamilies.dist_ef_add_unit (S := T.A) x l
  -- `Q₁X` at the two ends of the bond against `X` at the centre of `x`
  have h₁ := H T x₀ hu hδ X x (by linarith) (fun κ κ' z hz ↦ hX κ κ' z (by linarith)) κ
    (T.fineBase x) (by rw [ef_fineBase, dist_self]; positivity)
  have h₂ := H T x₀ hu hδ X (x + unit _ l)
    (by linarith [dist_triangle (T.A.ef (x + unit _ l)) (T.A.ef x) (T.A.ef x₀)])
    (fun κ κ' z hz ↦ hX κ κ' z (by
      linarith [dist_triangle (T.shift.fine.ef z) (T.A.ef (x + unit _ l)) (T.A.ef x)]))
    κ (T.fineBase x) (by rw [ef_fineBase, dist_comm]; linarith)
  obtain ⟨hm, hW⟩ := hu.coarse l x (by linarith)
  have hδ₀ : 0 ≤ δ := hu.nonneg (by linarith [dist_nonneg (x := T.A.ef x) (y := T.A.ef x₀)])
  have hZ : T.spacing * ‖AdF1 u X κ (T.fineBase x)‖ ≤ r := by
    rw [AdF1, G.opNorm_Ad (hu.mem _)]
    exact (le_add_of_nonneg_right (by positivity)).trans
      (hX κ l (T.fineBase x) (by rw [ef_fineBase, dist_self]; positivity))
  have hr : 0 ≤ r := le_trans (by positivity) hZ
  have h₃ : a0 T.A * ‖Dfw (aC T.A) T.quadA.U l (T.shift.fieldMap T.quadB.U X κ) x‖ ≤ _ :=
    neg_le_sub_iff_le_add.1 (abs_le.1 (abs_norm_AdF1_sub_sub_le (u := u ∘ T.fineBase)
      (fun z ↦ hu.mem (T.fineBase z)) ha (T.shift.fieldMap T.quadB.U X) κ l hm)).1
  have hF : ‖AdF1 (u ∘ T.fineBase) (T.shift.fieldMap T.quadB.U X) κ (x + unit _ l)‖ =
      ‖T.shift.fieldMap T.quadB.U X κ (x + unit _ l)‖ := G.opNorm_Ad (hu.mem _) _
  generalize T.shift.fieldMap T.quadB.U X = Y at *
  generalize AdF1 u X κ (T.fineBase x) = Z at *
  set q := a0 T.A / T.spacing
  have hq₀ : 0 ≤ q := by positivity
  -- the size of `Q₁X` at the second end
  have h₄ : T.spacing * ‖Y κ (x + unit _ l)‖ ≤ (1 + C) * r := by
    rw [← hF]
    have h₅ := mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' (AdF1 (u ∘ T.fineBase) Y κ
      (x + unit _ l)) Z) ht.le
    linarith [mul_le_of_le_one_right (mul_nonneg hC hr) hq]
  have h₅ : T.spacing * (2 * ‖(T.quadA.U.gauge (u ∘ T.fineBase) l x : Mat) - 1‖ *
      ‖Y κ (x + unit _ l)‖) ≤ 2 * c * (1 + C) * r * q := by
    calc _ = 2 * ‖(T.quadA.U.gauge (u ∘ T.fineBase) l x : Mat) - 1‖ *
          (T.spacing * ‖Y κ (x + unit _ l)‖) := by ring
      _ ≤ 2 * (c * q) * ((1 + C) * r) := by
          have := hW.trans (mul_le_mul_of_nonneg_right hδ hq₀)
          gcongr
      _ = _ := by ring
  have h₆ := norm_sub_le_norm_sub_add_norm_sub
    (AdF1 (u ∘ T.fineBase) Y κ (x + unit _ l)) Z (AdF1 (u ∘ T.fineBase) Y κ x)
  rw [norm_sub_rev Z] at h₆
  refine (mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_left h₆ _)) ht.le).trans ?_
  linarith

end TwoRunStep

end CoreLean.WilsonLoop
