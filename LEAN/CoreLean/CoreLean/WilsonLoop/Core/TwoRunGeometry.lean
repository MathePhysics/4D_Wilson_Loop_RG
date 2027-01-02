module

public import CoreLean.WilsonLoop.Core.CellBalls
public import CoreLean.WilsonLoop.Core.StepWalksUpstream
public import CoreLean.WilsonLoop.Core.WalkParameters

/-!
# The numbers and the geometry of a step of two runs

## Main definitions

* `TwoRunNumbers`: the numbers on which the constants of the comparison of two runs depend.
* `TwoRunNumbers.IsChosenFor`: the numbers are those of the Core for `L`, `M_w`, `β` and `κ₁`.
* `TwoRunNumbers.IsBlockExponent`: the block size `M = L^m` is large for the numbers.
* `TwoRunGeometry`: the geometry of a step of two runs.
* `SeqDom.IsWalkGeometry`: the conditions under which the walks of a step exist on a sequence.

## Main statements

* `SeqDom.IsWalkGeometry.fine`: the conditions hold for run B if they hold for run A.
* `IsWalkStep.isWalkGeometry`: they hold for the sequence of the walks of a step of the Core.
* `TwoRunGeometry.isWide`, `TwoRunGeometry.le_top`: the two properties of the geometry which every
  pair of walk families has.

## Implementation notes

* **`TwoRunGeometry` does not contain `IsWalkGeometry`.**  Families of walks force the cubes of the
  parameters to fit in the torus and the Dirichlet domain to be the torus.  The geometry does not
  imply either, so the existence of the families is stated under `IsWalkGeometry`.
* **The order of the choices** is that of Core `def:block-size` and `def:parameter-operators`(i):
  `M_w`, then the numbers, then the block size `M = L^m`, and then the torus, which has to contain a
  cube of the side `M a_n`.

## References

* Supplement `def:two-run-step`, `def:two-run-families`, `prop:two-run-families-second`.
* Core `def:block-size`, `def:step-setting`, `def:parameter-operators`, `lem:parameter-walks`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit

namespace WilsonLoop

/-! ### The numbers -/

/-- **The numbers of a step of two runs**, on which the constants of the comparison depend besides
the gauge group (Supplement `def:two-run-step`, `prop:two-run-families-second`).  The block size `M`
is not among them. -/
structure TwoRunNumbers where
  /-- The scale factor. -/
  L : ℕ
  /-- The block size of the walks is `M_w = L^{m_w}`. -/
  mw : ℕ
  /-- The walk radius. -/
  RW : ℕ
  /-- The radius of the local domains. -/
  RX : ℕ
  /-- The exponent `β` of the block norms of run A. -/
  β : ℝ
  /-- `0 < β`. -/
  β_pos : 0 < β
  /-- `β < 1`. -/
  β_lt_one : β < 1
  /-- The parameter `κ₁`. -/
  κ : ℝ
  /-- `0 ≤ κ₁`. -/
  κ_nonneg : 0 ≤ κ
  /-- The radius `κ' > κ₁` of the families: they are defined for `|s(Δ)| < e^{κ'}`. -/
  κfam : ℝ
  /-- `κ₁ < κ'`. -/
  κ_lt_κfam : κ < κfam
  /-- The common constant of the families. -/
  B : ℝ
  /-- The common rate of the families. -/
  δ : ℝ
  /-- The rate of the field estimates, and of the weights in (T1)-(T3). -/
  θ : ℝ
  /-- `0 < θ`. -/
  θ_pos : 0 < θ
  /-- The smallness constant of the cube domains. -/
  ccube : ℝ
  /-- The smallness constant of the local domains. -/
  cE : ℝ
  /-- The bound of the second entries in the local domains. -/
  γ : ℝ
  /-- The radius of the ball of the linearising map. -/
  a₃ : ℝ
  /-- The radius of the ball of the fixed point. -/
  a₅ : ℝ
  /-- The constraint radius `c₁₂`. -/
  c₁₂ : ℝ
  /-- `0 < c₁₂`. -/
  c₁₂_pos : 0 < c₁₂
  /-- The field bound `C₁₉`. -/
  C₁₉ : ℝ
  /-- The constant `B_s` of (T1)-(T3). -/
  Bs : ℝ
  /-- The constant `C'_fam` of the closeness of the families. -/
  Cfam : ℝ
  /-- The rate `δ'_fam` of the closeness of the families. -/
  δfam : ℝ
  /-- `0 < δ'_fam`. -/
  δfam_pos : 0 < δfam

namespace TwoRunNumbers

variable (ν : TwoRunNumbers)

/-- **`β₀ = ½(1 + β)`**, the exponent of run B (Supplement `def:two-run-families`). -/
def β₀ : ℝ := (1 + ν.β) / 2

/-- **The exponent `γ_u`**, after its decrease before Supplement `lem:two-run-vertex`. -/
def γu : ℝ := ν.β₀ * (ν.β₀ - ν.β) / (2 * (1 + ν.β₀)) * (ν.β₀ - ν.β) / (4 + ν.β₀)

theorem β_lt_β₀ : ν.β < ν.β₀ := by have := ν.β_lt_one; unfold β₀; linarith

/-- The Hölder exponent of run B in Supplement `def:two-run-families` is positive. -/
theorem β₀_pos : 0 < ν.β₀ := ν.β_pos.trans ν.β_lt_β₀

/-- The Hölder exponent of run B in Supplement `def:two-run-families` is strictly below one. -/
theorem β₀_lt_one (ν : TwoRunNumbers) : ν.β₀ < 1 := by
  unfold β₀
  linarith [ν.β_lt_one]

theorem γu_pos : 0 < ν.γu := by
  have h := sub_pos.2 ν.β_lt_β₀
  have h₀ := ν.β₀_pos
  unfold γu
  positivity

/-- The decreased exponent `γ_u` before Supplement `lem:two-run-vertex` is at most the exponent
`β₀` of run B from `def:two-run-families`. -/
theorem γu_le_β₀ : ν.γu ≤ ν.β₀ := by
  have hd := sub_pos.2 ν.β_lt_β₀
  have hd₁ : ν.β₀ - ν.β ≤ 1 := (sub_le_self _ ν.β_pos.le).trans ν.β₀_lt_one.le
  have h₀ := ν.β₀_pos
  unfold γu
  rw [div_le_iff₀ (by positivity)]
  have h₁ : ν.β₀ * (ν.β₀ - ν.β) / (2 * (1 + ν.β₀)) ≤ ν.β₀ := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) h₀.le
  exact mul_le_mul h₁ (by linarith) hd.le h₀.le

/-- **The numbers are those of the Core** for `L`, the block size `M_w = L^{m_w}` of the walks, the
exponent `β` and the parameter `κ₁` (Core `def:parameter-operators`(i), `prop:parameter-field`;
Supplement `lem:two-run-parameter-operators`): `R_X = 50L`, `R_W = 4R_X`, `B_s ≤ C' e^{16κ₁}`, the
thresholds are positive, and the second entry is small for the radius `κ'` of the families. -/
structure IsChosenFor (L mw : ℕ) (β κ C' : ℝ) : Prop where
  /-- The scale factor is `L`. -/
  L_eq : ν.L = L
  /-- The block size of the walks is `L^{m_w}`. -/
  mw_eq : ν.mw = mw
  /-- `R_X = 50L`. -/
  RX_eq : ν.RX = 50 * L
  /-- `R_W = 4R_X = 200L`. -/
  RW_eq : ν.RW = 200 * L
  /-- The exponent of run A is `β`. -/
  β_eq : ν.β = β
  /-- The parameter is `κ₁`. -/
  κ_eq : ν.κ = κ
  /-- `B_s ≤ C' e^{16κ₁}`. -/
  Bs_le : ν.Bs ≤ C' * Real.exp (16 * κ)
  /-- `0 < δ`. -/
  δ_pos : 0 < ν.δ
  /-- `0 < c_□`. -/
  ccube_pos : 0 < ν.ccube
  /-- `0 < c_E`. -/
  cE_pos : 0 < ν.cE
  /-- `0 < γ`. -/
  γ_pos : 0 < ν.γ
  /-- `γ e^{112κ'} ≤ c₁₂`. -/
  γ_le : ν.γ * Real.exp (112 * ν.κfam) ≤ ν.c₁₂
  /-- `0 < a₃`. -/
  a₃_pos : 0 < ν.a₃
  /-- `0 < a₅`. -/
  a₅_pos : 0 < ν.a₅

/-- **The block size `M = L^m` is large for the numbers** (Core `eq:block-size`): it dominates the
cubes of the walks, and it absorbs `κ'` and `log L` at the rate `δ` of the families and `κ₁` and
`log L` at the rate `δ'_fam` of their closeness. -/
structure IsBlockExponent (m : ℕ) : Prop where
  /-- `(20 + 2R_W) L M_w ≤ M`. -/
  walkBlock : (20 + 2 * ν.RW) * ν.L * ν.L ^ ν.mw ≤ ν.L ^ m
  /-- `2¹⁴ κ' ≤ δ M`. -/
  rate_le : 2 ^ 14 * ν.κfam ≤ ν.δ * (ν.L : ℝ) ^ m
  /-- `2¹⁴ κ₁ ≤ δ'_fam M`. -/
  rate_fam_le : 2 ^ 14 * ν.κ ≤ ν.δfam * (ν.L : ℝ) ^ m
  /-- `16 log L ≤ δ M`. -/
  log_le : 16 * Real.log ν.L ≤ ν.δ * (ν.L : ℝ) ^ m
  /-- `16 log L ≤ δ'_fam M`. -/
  log_fam_le : 16 * Real.log ν.L ≤ ν.δfam * (ν.L : ℝ) ^ m

variable {ν} in
/-- A larger block size is large as well. -/
theorem IsBlockExponent.mono {m m' : ℕ} (h : ν.IsBlockExponent m) (hm : m ≤ m') (hL : 1 ≤ ν.L)
    (hδ : 0 ≤ ν.δ) : ν.IsBlockExponent m' := by
  have hp : (ν.L : ℝ) ^ m ≤ (ν.L : ℝ) ^ m' := pow_le_pow_right₀ (by exact_mod_cast hL) hm
  have h₁ := mul_le_mul_of_nonneg_left hp hδ
  have h₂ := mul_le_mul_of_nonneg_left hp ν.δfam_pos.le
  exact ⟨h.walkBlock.trans (Nat.pow_le_pow_right hL hm), h.rate_le.trans h₁, h.rate_fam_le.trans h₂,
    h.log_le.trans h₁, h.log_fam_le.trans h₂⟩

end TwoRunNumbers

/-! ### The geometry -/

/-- **A union of cubes of `π_n`** (Core `def:parameter-operators`(i)). -/
def IsCellUnion (T : SeqDom) (m n : ℕ) (X : Set (Tor (ellT T.L T.mT))) : Prop :=
  ∃ C ⊆ Lat (ellT T.L T.mT) (piSide (S := T) m n), X = ⋃ c ∈ C, cell (piSide (S := T) m n) c

/-- **The geometry of a step of two runs** (Supplement `def:two-run-step`) from `a_n` to `a_{n+1}`
in the torus setting, with a set `Y`, for the numbers `ν`. -/
structure TwoRunGeometry (ν : TwoRunNumbers) where
  /-- The old sequence of run A, with the block size of the walks. -/
  A : SeqDom
  /-- The old sequence of run B is `shift.fine`. -/
  shift : A.IsLocalShift
  /-- The scale factor of the step. -/
  L_eq : A.L = ν.L
  /-- The block size of the walks. -/
  mM_eq : A.mM = ν.mw
  /-- The cubes of the parameters have the side `M a_n`, `M = L^m`. -/
  m : ℕ
  /-- The scale of the step. -/
  n : ℕ
  /-- `n ≥ 1`. -/
  one_le_n : 1 ≤ n
  /-- `n ≤ k`. -/
  n_le : n ≤ A.k
  /-- The torus setting of run A. -/
  Ω_eq : ∀ j ≤ n, A.Ω j = Set.univ
  /-- The layers end at `Γ_n`. -/
  Ω_succ_eq : A.Ω (n + 1) = ∅
  /-- The torus setting of run B at its additional scale. -/
  E_eq : shift.E = Set.univ
  /-- The bound of the block size of the walks. -/
  hM : 12 ≤ A.L ^ A.mM
  /-- The bound of the separation. -/
  hR : 12 * A.L ≤ A.R
  /-- The Dirichlet domain. -/
  ΩD : Set (Tor (ellT A.L A.mT))
  /-- The Dirichlet domain is a union of cubes of the walks of run A. -/
  hDA : GridDirichlet A hM hR ΩD
  /-- The Dirichlet domain is a union of cubes of the walks of run B. -/
  hDB : GridDirichlet shift.fine hM hR ΩD
  /-- The conditions of Core `lem:parameter-walks` on `L`, `M` and the separation. -/
  setting : ParamSetting A ν.RW m n
  /-- The condition of Core `lem:parameter-walks` on `M`, for the rate `δ'_fam`. -/
  rate_le : 2 ^ 14 * ν.κ ≤ ν.δfam * (A.L : ℝ) ^ m
  /-- The set of the quadruples. -/
  Y : Set (Tor (ellT A.L A.mT))
  /-- `Y` is a union of cubes of `π_n`. -/
  isCellUnion : IsCellUnion A m n Y

/-- **The conditions under which the walks of a step exist** on a sequence `S` with the block size
`M_w` of the walks, for the cubes of the side `M a_n`, `M = L^m`, and the Dirichlet domain `Ω_D`
(Core `def:step-setting`, `def:parameter-operators`(i)). -/
structure _root_.CoreLean.Lattices.SeqDom.IsWalkGeometry (S : SeqDom) (m n : ℕ)
    (ΩD : Set (Tor (ellT S.L S.mT))) : Prop where
  /-- `n < k`. -/
  lt_k : n < S.k
  /-- A cube of the side `M a_n` fits in the torus. -/
  le_top : m + n ≤ S.mT + S.k
  /-- `10 M_w < L^{m_𝕋}`. -/
  ten_mul_lt : 10 * S.L ^ S.mM < S.L ^ S.mT
  /-- The separation is at least `27M/M_w`. -/
  separation : 27 * S.L ^ m ≤ S.R * S.L ^ S.mM
  /-- The Dirichlet domain is the torus. -/
  domain : ΩD = Set.univ

/-- **The conditions for run B follow from those for run A.** -/
theorem _root_.CoreLean.Lattices.SeqDom.IsWalkGeometry.fine {A : SeqDom} (sh : A.IsLocalShift)
    {m n : ℕ} {ΩD : Set (Tor (ellT A.L A.mT))} (h : A.IsWalkGeometry m n ΩD) :
    sh.fine.IsWalkGeometry m (n + 1) ΩD where
  lt_k := Nat.succ_lt_succ h.lt_k
  le_top := Nat.succ_le_succ h.le_top
  ten_mul_lt := h.ten_mul_lt
  separation := h.separation
  domain := h.domain

/-- **The sequence of the walks of a step of the Core satisfies the conditions**, on the torus, with
the block size `M = L^m` of the step (Core `def:parameter-operators`(i)): the block size of a
sequence of domains is at most the side of the torus, and the separation is `R M/M_w` with
`R ≥ 27`. -/
theorem IsWalkStep.isWalkGeometry {L mw Rw n : ℕ} {ϱ : ℝ} {S : SeqDom}
    (h : IsWalkStep L mw ϱ Rw S n) (hL : 1 ≤ L) (hw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) :
    (walkSeq S n mw hw hC).IsWalkGeometry S.mM n Set.univ where
  lt_k := h.lt_k
  le_top := by
    have h₁ : S.mM ≤ S.mT := S.mM_le
    have h₂ := h.lt_k
    change S.mM + n ≤ S.mT + S.k
    omega
  ten_mul_lt := by
    change 10 * S.L ^ mw < S.L ^ S.mT
    rw [h.L_eq]
    refine lt_of_lt_of_le ?_ (h.walkBlock_le.trans (Nat.pow_le_pow_right hL S.mM_le))
    exact Nat.mul_lt_mul_of_pos_right (by nlinarith only [hL]) (pow_pos hL mw)
  separation := by
    change 27 * S.L ^ S.mM ≤ S.R * S.L ^ (S.mM - mw) * S.L ^ mw
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (show mw ≤ S.mM from hw)]
    exact Nat.mul_le_mul_right _ h.le_R
  domain := rfl

namespace TwoRunGeometry

variable {ν : TwoRunNumbers} {Γ : TwoRunGeometry ν}

/-- The Dirichlet domain is wide, for both runs. -/
theorem isWide (h : Γ.A.IsWalkGeometry Γ.m Γ.n Γ.ΩD) :
    Γ.A.IsWide Γ.ΩD ∧ Γ.shift.fine.IsWide Γ.ΩD := ⟨Or.inl h.domain, Or.inl h.domain⟩

/-- The cubes of the parameters fit in the torus, for both runs. -/
theorem le_top (h : Γ.A.IsWalkGeometry Γ.m Γ.n Γ.ΩD) :
    Γ.m + Γ.n ≤ Γ.A.mT + Γ.A.k ∧ Γ.m + (Γ.n + 1) ≤ Γ.shift.fine.mT + Γ.shift.fine.k :=
  ⟨h.le_top, (h.fine Γ.shift).le_top⟩

end TwoRunGeometry

end WilsonLoop
end CoreLean
