module

public import CoreLean.RemRows
public import CoreLean.UnitLatticeIIIProof
public import CoreLean.WilsonLoop.Core.StepMoveField
public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunUnitMaps

/-!
# The data of the fluctuation in two runs

The field `A` of the unit lattice enters the functions of a step through the data `𝔟`, which are
`a_n⁻¹B'(gA)` on the bonds of the layer `Γ_n` and `0` on the other bonds of the layers.  This file
forms them for the two runs of a step at a common coupling and proves that they are the same, that
they have values in `𝔤` for `A` with values in `𝔤`, and that they are at most `C g‖A‖`.

## Main definitions

* `RetainedUnit.unitRows`: the data `𝔟` of a field on the bonds of `T^{(n)}`.
* `TwoRunStep.unitConfigA`, `TwoRunStep.unitConfigB`: the averages `V^{(n)}` of the two runs.
* `TwoRunStep.UnitFrame`: the coordinate setting of the unit lattice at `V^{(n)}`.
* `TwoRunStep.UnitFrame.dataA`, `TwoRunStep.UnitFrame.dataB`: the data `𝔟` of the two runs.

## Main statements

* `RetainedUnit.exists_norm_Bprime_le`, `RetainedUnit.Bprime_mem_lieC`: the size and the values of
  the field `B'`.
* `TwoRunStep.unitConfigB_cast`, `TwoRunStep.UnitFrame.rowMap_dataB`,
  `TwoRunStep.UnitFrame.gaugeTerm_eq`, `TwoRunStep.UnitFrame.VJ_eq`: Supplement
  `prop:two-run-remainder`(i) for `V^{(n)}`, `𝔟`, `G_y`, and `𝐕_J`.  The maps `C`, `h`, `D̃` and the
  terms `J_c`, `J_b` are in `Core/TwoRunUnitMaps.lean`.

## References

* Supplement `prop:two-run-remainder`(i), (ii).
* Core `lem:remainder-local`, `lem:unit-maps`, `def:unit-average`, `def:coordinate-setting`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal WalkFamilies
  BlockFormDirichlet RelativeAverage AxialReference
  WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace RetainedUnit

/-! ### The field `B'` -/

section Bprime

variable {h m k j : ℕ} {rM : ℝ}

/-- **The field `B'` has values in `𝔤ᶜ`** for `B̃` with values in `𝔤ᶜ` and `‖CB̃‖ ≤ a₇` (Core
`lem:unit-maps`). -/
theorem Bprime_mem_lieC (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (hj : j < k) (hG : G.LieInput) (hGc : IsClosed G.mats) (hrM : 0 < rM)
    {B : Form1 N (nn h m k j)} (hB : ∀ ν z, B ν z ∈ G.lieC) (hC : ‖σ.Cmap B‖ ≤ a7 h rM) (ν : Fin 4)
    (z : Site (nn h m k j)) : Bprime σ B ν z ∈ G.lieC := by
  obtain ⟨r, hr, -, hLog⟩ := log_mem_lie G hGc
  have hLog' (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (hW : W ∈ G.carrier)
      (hW' : ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r) :
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie :=
    (hLog W hW _ hW' le_rfl).1
  have hCm := Cmap_mem_lieC σ hh hm hj hG hGc hr hLog' hrM hB
  refine (G.lieCSubmodule hG).sub_mem (hCm ν z)
    (sigma_hmap_mem_lieC σ hh hm hj hG hGc hr hLog' hrM (fun c hc ↦ ?_) ν z)
  rw [Dset_of_mem σ hc]
  exact Dt_mem_lieC (coordBondHyp σ hh hm hj hc) hG hGc hr hLog' hrM hCm
    ((normC_le_norm _ _ _).trans hC)

/-- **`‖B'(B̃)‖ ≤ C‖B̃‖`** near `0`, with values in `𝔤` at a real setting for `B̃` with values in
`𝔤`, and in `𝔤ᶜ` for `B̃` with values in `𝔤ᶜ` (Core, the proof of `lem:remainder-local`).  The
numbers depend on `L`, `G` and the radius `r_M` only. -/
theorem exists_norm_Bprime_le (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ) :
    ∃ ρ > 0, ∀ rM, 0 < rM → rM ≤ ρ → ∃ a > 0, ∃ C > 0, ∀ {m k j : ℕ}
      (σ : CoordSetting G (r0 h rM) h m k j), 1 ≤ h → 1 ≤ m → j < k → ∀ B : Form1 N (nn h m k j),
      ‖B‖ ≤ a → ‖Bprime σ B‖ ≤ C * ‖B‖ ∧
        ((∀ μ z, B μ z ∈ G.lieC) → ∀ μ z, Bprime σ B μ z ∈ G.lieC) ∧
        (σ.IsReal → (∀ μ z, B μ z ∈ G.lie) → ∀ μ z, Bprime σ B μ z ∈ G.lie) := by
  obtain ⟨r, hr, -, hLog⟩ := log_mem_lie G hGc
  have hLr := Lr_pos h
  refine ⟨r / (16 * Lr h), by positivity, fun rM hrM hrM' ↦ ?_⟩
  have ha₇ := a7_pos (h := h) hrM
  have hK : 0 ≤ 2 * Lr h ^ 3 * Cul h rM := by unfold Cul; positivity
  set K := 2 * Lr h ^ 3 * Cul h rM with hKdef
  refine ⟨min 1 (a7 h rM / (2 + 2 * K)), by positivity,
    (1 + K) + K * (1 + K) ^ 2, by positivity, ?_⟩
  intro m k j σ hh hm hj B hB
  obtain ⟨hB₁, hB₂⟩ := le_min_iff.1 hB
  have hB₀ := norm_nonneg B
  have hBK : (1 + K) * ‖B‖ ≤ a7 h rM := by
    have := (le_div_iff₀ (by positivity)).1 hB₂
    nlinarith
  refine ⟨(norm_Bprime_quad σ hh hm hj hrM B hBK).trans ?_, fun hBc ↦ ?_, fun hσ hBr ↦ ?_⟩
  · rw [← hKdef, mul_pow, add_mul]
    have : ‖B‖ ^ 2 ≤ ‖B‖ := by nlinarith
    have hK' : 0 ≤ K * (1 + K) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hK']
  · exact Bprime_mem_lieC σ hh hm hj hG hGc hrM hBc
      ((norm_Cmap_le σ hh hm hj hrM B).trans hBK)
  · refine Bprime_mem_lie σ hh hm hj hG hGc hσ (fun W hW hW' ↦ (hLog W hW _ hW' le_rfl).1) hrM hrM'
      (a8 := a7 h rM / (2 + 2 * K)) ?_ hBr hB₂
    rw [show 2 + 4 * Lr h ^ 3 * Cul h rM = 2 + 2 * K by rw [hKdef]; ring]
    exact (mul_div_cancel₀ _ (by positivity)).le

end Bprime

/-! ### The data of a field on the unit lattice -/

open Classical in
/-- **The data `𝔟` of a field `B'` on the bonds of `T^{(n)}`** (Core `lem:remainder-local`):
`a_n⁻¹B'` on the bonds of the layer `n`, and `0` on the other bonds of the layers.  This is
`constraintRowL` for a sequence which need not be the old sequence of a step. -/
def unitRows (S : SeqDom) (n : ℕ) (B : Form1 N (nn (hS S) S.mT S.k n)) : LBond S → Mat :=
  fun c ↦ if c.scale = n then ((c.ac : ℝ) : ℂ)⁻¹ • B c.1.2.2 (crd S n c.1.2.1) else 0

variable {S : SeqDom} {n : ℕ} {B : Form1 N (nn (hS S) S.mT S.k n)}

omit [NeZero N] in
/-- The data of the bonds of the old sequence of a step are those of upstream's `constraintRowL`. -/
theorem constraintRowL_eq_unitRows {Ω : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))}
    (c : retainedLayerBonds (oldSeq S n) Ω) :
    constraintRowL S n B c = unitRows (oldSeq S n) n B c.val :=
  constraintRowL_apply S n B c

omit [NeZero N] in
theorem unitRows_mem_lie (hB : ∀ μ x, B μ x ∈ G.lie) (c : LBond S) : unitRows S n B c ∈ G.lie := by
  unfold unitRows
  split_ifs
  · rw [← Complex.ofReal_inv]
    exact G.smul_mem_lie (hB _ _) _
  · exact G.zero_mem_lie

omit [NeZero N] in
theorem unitRows_mem_lieC (hG : G.LieInput) (hB : ∀ μ x, B μ x ∈ G.lieC) (c : LBond S) :
    unitRows S n B c ∈ G.lieC := by
  unfold unitRows
  split_ifs
  · exact (G.lieCSubmodule hG).smul_mem _ (hB _ _)
  · exact (G.lieCSubmodule hG).zero_mem

/-- **`‖𝔟‖_{∞,(-1)} ≤ ‖B'‖_∞`.** -/
theorem layerNorm_unitRows_le (Z : Set (Tor (ellT S.L S.mT))) :
    retainedTripleSetLayerNorm Z (fun _ ↦ 1) (rowsOf Z (unitRows S n B)) ≤ ‖B‖ := by
  refine (retainedTripleSetLayerNorm_le _ _ _ (norm_nonneg B)).2 fun c ↦ ?_
  have hac := LBond.ac_pos c.val
  simp only [retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul]
  change c.val.ac * ‖unitRows S n B c.val‖ ≤ _
  unfold unitRows
  split_ifs
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hac.le, ← mul_assoc,
      mul_inv_cancel₀ hac.ne', one_mul]
    exact (norm_le_pi_norm (B _) _).trans (norm_le_pi_norm B _)
  · rw [norm_zero, mul_zero]
    exact norm_nonneg B

omit [NeZero N] in
/-- **The data of corresponding fields are the same in the two runs** (Supplement
`prop:two-run-remainder`(i)). -/
theorem rowMap_unitRows {A : SeqDom} (sh : A.IsLocalShift) (hE : sh.E = Set.univ) {n : ℕ}
    (hΩ : A.Ω n = Set.univ) (B : Form1 N (nn (hS A) A.mT (A.k + 1) (n + 1))) :
    sh.rowMap hE (unitRows sh.fine (n + 1) B) =
      unitRows A n (B.cast (nn_succ_succ (hS A) A.mT A.k n)) := by
  funext c
  by_cases hc : c.scale = n
  · subst hc
    have hy := sh.crd_shift ⟨(c.scale, c.1.2.1), c.2.1, ⟨hΩ ▸ Set.mem_univ _, c.2.2.1⟩, c.2.2.2.2.1⟩
    have hB : B c.1.2.2 (crd sh.fine (c.scale + 1) c.1.2.1) =
        B.cast (nn_succ_succ (hS A) A.mT A.k c.scale) c.1.2.2 (crd A c.scale c.1.2.1) := by
      rw [← hy]
      exact (Form1.cast_apply_cast _ B _ _).symm
    have hac : (sh.layerBond hE c).ac = c.ac := A.sp_shift c.scale
    refine (ite_eq_left (by rfl)).trans (Eq.trans ?_ (ite_eq_left rfl).symm)
    rw [hac]
    exact congrArg _ hB
  · exact (ite_eq_right fun h ↦ hc (Nat.succ_injective h)).trans (ite_eq_right hc).symm

end RetainedUnit

/-! ### The data of the two runs of a step -/

namespace WilsonLoop.TwoRunStep

open RetainedUnit

variable {hG : G.LieInput} {ν : TwoRunNumbers} (T : TwoRunStep hG ν)

/-- The configuration `V^{(n)} = M^n(Ũ)` of the unit lattice of run A. -/
def unitConfigA : Config N (nn (hS T.A) T.A.mT T.A.k T.n) := Vq (hS T.A) T.A.mT T.A.k T.quadA.U T.n

/-- The configuration `V^{(n)} = M^{n+1}(U^B)` of the unit lattice of run B. -/
def unitConfigB : Config N (nn (hS T.A) T.A.mT (T.A.k + 1) (T.n + 1)) :=
  Vq (hS T.A) T.A.mT (T.A.k + 1) T.quadB.U (T.n + 1)

/-- **The configuration `V^{(n)}` is the same in the two runs** (Supplement
`prop:two-run-remainder`(i)). -/
theorem unitConfigB_cast :
    T.unitConfigB.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k T.n) = T.unitConfigA :=
  T.average_eq T.n

/-- **The coordinate setting of the unit lattice of a step** (Core `def:coordinate-setting`,
`lem:remainder-local`): the frame `(c', b')` with the reference configuration `V^{(n)}`, which is a
gauge field, on the lattices `T^{(n)}` and `T^{(n+1)}`.  `RetainedUnit.stepSetting` gives the
setting of a configuration which satisfies the bond hypotheses of Core `lem:unit-average-bond`. -/
structure UnitFrame (rM : ℝ) where
  /-- The coordinate setting. -/
  setting : CoordSetting G (r0 (hS T.A) rM) (hS T.A) T.A.mT T.A.k T.n
  /-- The reference configuration is `V^{(n)}`. -/
  config_eq : setting.Vref = T.unitConfigA
  /-- The setting is real. -/
  isReal : setting.IsReal
  /-- `m_𝕋 ≥ 1`. -/
  one_le_mT : 1 ≤ T.A.mT
  /-- The step is one of run A: `n < k`. -/
  n_lt : T.n < T.A.k

namespace UnitFrame

variable {T} {rM : ℝ} (F : T.UnitFrame rM)

/-- The coarse bonds `c'` as bonds of run B. -/
def csetB : Finset (Fin 4 × CoarseL (hS T.A) T.A.mT (T.A.k + 1) (T.n + 1)) :=
  F.setting.cset.map (coarseBond (hS T.A) T.A.mT T.A.k T.n).symm.toEmbedding

/-- The fine bonds `b'` as bonds of run B. -/
def bsetB : Finset (Fin 4 × FineL (hS T.A) T.A.mT (T.A.k + 1) (T.n + 1)) :=
  F.setting.bset.map (fineBond (hS T.A) T.A.mT T.A.k T.n).symm.toEmbedding

theorem csetB_map : F.csetB.map (coarseBond (hS T.A) T.A.mT T.A.k T.n).toEmbedding =
    F.setting.cset := by
  simp [csetB, Finset.map_map]

theorem bsetB_map : F.bsetB.map (fineBond (hS T.A) T.A.mT T.A.k T.n).toEmbedding =
    F.setting.bset := by
  simp [bsetB, Finset.map_map]

variable (g : ℝ) (A : Form1 N (nn (hS T.A) T.A.mT T.A.k T.n))

/-- The field `A` as a field on the lattice `T^{(n+1)}` of run B. -/
def fieldOfB : Form1 N (nn (hS T.A) T.A.mT (T.A.k + 1) (T.n + 1)) :=
  A.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k T.n).symm

/-- **The field `B'(gA)` of run A.** -/
def unitFieldA : Form1 N (nn (hS T.A) T.A.mT T.A.k T.n) := Bprime F.setting ((g : ℂ) • A)

/-- **The field `B'(gA)` of run B**, formed at `M^{n+1}(U^B)` with the bonds of run B. -/
def unitFieldB : Form1 N (nn (hS T.A) T.A.mT (T.A.k + 1) (T.n + 1)) :=
  BprimeW F.csetB F.bsetB rM T.unitConfigB ((g : ℂ) • fieldOfB A)

/-- **The data `𝔟(A)` of run A** at the coupling `g` (Core `lem:remainder-local`). -/
def dataA : LBond T.A → Mat := unitRows T.A T.n (F.unitFieldA g A)

/-- **The data `𝔟(A)` of run B** at the coupling `g` (Core `lem:remainder-local`). -/
def dataB : LBond T.shift.fine → Mat := unitRows T.shift.fine (T.n + 1) (F.unitFieldB g A)

theorem smul_fieldOfB_cast : ((g : ℂ) • fieldOfB A).cast
    (nn_succ_succ (hS T.A) T.A.mT T.A.k T.n) = (g : ℂ) • A := by
  refine ((Form1.castₗ _).map_smul _ _).trans (congrArg _ ?_)
  exact (Form1.castₗ (nn_succ_succ (hS T.A) T.A.mT T.A.k T.n)).apply_symm_apply A

/-- **The field `B'` is the same in the two runs** (Supplement `prop:two-run-remainder`(i)). -/
theorem unitFieldB_cast : (F.unitFieldB g A).cast (nn_succ_succ (hS T.A) T.A.mT T.A.k T.n) =
    F.unitFieldA g A := by
  rw [unitFieldB, BprimeW_succ, F.csetB_map, F.bsetB_map, T.unitConfigB_cast,
    smul_fieldOfB_cast, unitFieldA, Bprime_eq_W, F.config_eq]

/-- **The data `𝔟` are the same in the two runs** (Supplement `prop:two-run-remainder`(i)). -/
theorem rowMap_dataB : T.shift.rowMap T.E_eq (F.dataB g A) = F.dataA g A :=
  (rowMap_unitRows T.shift T.E_eq (T.Ω_eq T.n le_rfl) _).trans
    (congrArg (unitRows T.A T.n) (F.unitFieldB_cast g A))

/-- **The gauge-fixing terms `G_y(A)` are the same in the two runs** (Supplement
`prop:two-run-remainder`(i)). -/
theorem gaugeTerm_eq (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) (T.n + 2))) :
    gaugeTerm T.unitConfigB (F.unitFieldB g A) (up (hS T.A) T.A.mT (T.A.k + 1) (T.n + 1) y)
        (hS T.A) =
      gaugeTerm T.unitConfigA (F.unitFieldA g A)
        (up (hS T.A) T.A.mT T.A.k T.n (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k (T.n + 1))))
        (hS T.A) := by
  rw [unitFieldB, gaugeTerm_succ, F.csetB_map, F.bsetB_map, T.unitConfigB_cast,
    smul_fieldOfB_cast, unitFieldA, Bprime_eq_W, F.config_eq]

/-- **`𝐕^B_J(Y; A) = 𝐕^A_J(Y; A)`** (Supplement `prop:two-run-remainder`(i)), at a common coupling
`g`, for corresponding unions `Y_r` of the terms of the Jacobian. -/
theorem VJ_eq {α : Type*} [DecidableEq α]
    (Yr : (Fin 4 × CoarseL (hS T.A) T.A.mT T.A.k T.n) ⊕ (Fin 4 × FineL (hS T.A) T.A.mT T.A.k T.n) →
      Finset α) (Y : Finset α) :
    RemainderLocal.VJ (F.csetB.disjSum F.bsetB)
        (Yr ∘ Equiv.sumCongr (coarseBond (hS T.A) T.A.mT T.A.k T.n)
          (fineBond (hS T.A) T.A.mT T.A.k T.n))
        (jacRW hG F.csetB F.bsetB rM T.unitConfigB g) Y (fieldOfB A) =
      RemainderLocal.VJ (F.setting.cset.disjSum F.setting.bset) Yr
        (jacRW hG F.setting.cset F.setting.bset rM T.unitConfigA g) Y A := by
  rw [VJ_succ, F.csetB_map, F.bsetB_map, T.unitConfigB_cast]
  exact congrArg _ ((Form1.castₗ (nn_succ_succ (hS T.A) T.A.mT T.A.k T.n)).apply_symm_apply A)

/-! ### The size and the values of the data -/

/-- **`‖𝔟‖_{∞,(-1)} ≤ ‖B'‖_∞`** for the data of run B, with the field `B'` of run A. -/
theorem normData_dataB_le (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) :
    T.normData Yc σ (F.dataB g A) ≤ ‖F.unitFieldA g A‖ := by
  refine (layerNorm_unitRows_le (S := T.shift.fine) (n := T.n + 1) _).trans_eq ?_
  rw [← F.unitFieldB_cast]
  exact (Form1.norm_cast _ _).symm

theorem unitFieldB_apply (μ : Fin 4) (x : Site (nn (hS T.A) T.A.mT (T.A.k + 1) (T.n + 1))) :
    F.unitFieldB g A μ x =
      F.unitFieldA g A μ (x.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k T.n)) := by
  rw [← F.unitFieldB_cast]
  exact (Form1.cast_apply_cast _ _ _ _).symm

end UnitFrame

variable (hG ν) in
/-- **The transfer from the field `A` to the data `𝔟`** (Supplement, the proof of
`prop:two-run-remainder`(ii); Core, the proof of `lem:remainder-local`): for `g‖A‖_∞` small,
`‖𝔟‖_{∞,(-1)} ≤ C g‖A‖_∞`, and `𝔟` has values in `𝔤` for `A` with values in `𝔤`, and in `𝔤ᶜ` for `A`
with values in `𝔤ᶜ`.  The numbers depend on `L`, `G` and the radius `r_M` only. -/
theorem exists_normData_dataB_le (hGc : IsClosed G.mats) :
    ∃ ρ > 0, ∀ rM, 0 < rM → rM ≤ ρ → ∃ a > 0, ∃ C > 0, ∀ (T : TwoRunStep hG ν)
      (F : T.UnitFrame rM) (g : ℝ) (A : Form1 N (nn (hS T.A) T.A.mT T.A.k T.n)),
      ‖(g : ℂ) • A‖ ≤ a →
        (∀ Yc σ, T.normData Yc σ (F.dataB g A) ≤ C * ‖(g : ℂ) • A‖) ∧
        ((∀ μ x, A μ x ∈ G.lieC) → ∀ c, F.dataB g A c ∈ G.lieC) ∧
        ((∀ μ x, A μ x ∈ G.lie) → ∀ c, F.dataB g A c ∈ G.lie) := by
  obtain ⟨ρ, hρ, H⟩ := exists_norm_Bprime_le hG hGc ((ν.L - 1) / 2)
  refine ⟨ρ, hρ, fun rM hrM hrM' ↦ ?_⟩
  obtain ⟨a, ha, C, hC, H⟩ := H rM hrM hrM'
  refine ⟨a, ha, C, hC, fun T F g A hA ↦ ?_⟩
  have hh : hS T.A = (ν.L - 1) / 2 := by rw [hS, T.L_eq]
  rw [← hh] at H
  have h₁ : 1 ≤ hS T.A := by
    have := T.famA.hL
    have := L_eq T.A
    omega
  obtain ⟨h₂, h₃, h₄⟩ := H F.setting h₁ F.one_le_mT F.n_lt ((g : ℂ) • A) hA
  refine ⟨fun Yc σ ↦ (F.normData_dataB_le g A Yc σ).trans h₂, fun hAc ↦ ?_, fun hAr ↦ ?_⟩
  · exact unitRows_mem_lieC hG fun μ x ↦ (F.unitFieldB_apply g A μ x).symm ▸
      h₃ (fun μ z ↦ (G.lieCSubmodule hG).smul_mem _ (hAc μ z)) _ _
  · exact unitRows_mem_lie fun μ x ↦ (F.unitFieldB_apply g A μ x).symm ▸
      h₄ F.isReal (fun μ z ↦ G.smul_mem_lie (hAr μ z) g) _ _

end WilsonLoop.TwoRunStep
end CoreLean
