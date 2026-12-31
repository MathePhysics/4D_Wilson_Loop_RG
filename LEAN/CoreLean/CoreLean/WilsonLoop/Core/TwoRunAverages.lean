module

public import CoreLean.WilsonLoop.Core.AverageDomain
public import CoreLean.WilsonLoop.Core.BlockMeanTransports
public import CoreLean.WilsonLoop.Core.ConeMeanTransports
public import CoreLean.WilsonLoop.Core.LevelGaugeAverage
public import CoreLean.WilsonLoop.Core.SequenceOperatorsCast

/-!
# The averages of two runs

The Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `def:two-local-sequences`,
`lem:two-run-averages`) compares run A, with the lattices `T^{(0)}, …, T^{(k)}`, with run B, which
has one more lattice `T^{(-1)}` below them. In the units of upstream's concrete layer the lattices
of run A are `Site (nn h m k j)`, `L = 2h + 1`, and those of run B are `Site (nn h m (k + 1) j)`;
the lattice of the index `j + 1` of run B is the lattice of the index `j` of run A (`nn_succ_succ`).
For a configuration `U` of `T^{(-1)}` this file defines the one-step operators from `T^{(-1)}` to
`T^{(0)}` and proves the lemma, except for one half of (iv) (see the implementation notes):

* (i) `Q^B_{n+1}(U) = Q^A_n(Ũ) Q₁` and `Q'^B_{n+1}(U) = Q'^A_n(Ũ) Q'₁`, with `Ũ = M(U)`
  (`castₗ_Qcomp_succ`, `castₗ_Qpcomp_succ`);
* (ii) `Q₁ D_U = D_Ũ Q'₁` (`firstQ_D0L_apply`), at each bond where the average is regular, in
  particular where the plaquettes are small on the two blocks (`firstQ_D0L_apply_of_plaqBoundHS`);
* (iii) `Q'₁ 𝓛' = 1` and `𝓛' = Q'₁ᵀ` (`firstQp_firstLift`, `firstLift_eq_transpose`);
* (iv) `0 ≤ 𝖺_n - 𝖺_{n+1} ≤ 𝖺_n L^{-2n}` (`aseq_succ_le`,
  `aseq_sub_aseq_succ_le`), and `𝖺₀ = 𝖺₁ = 𝖺` by definition.

## Main definitions

* `CoreLean.SequenceOperators.blockLift`: the transported block-constant lift of `0`-forms of one
  step, `(𝓛'μ)(x) = Ad_{V(y, x)}⁻¹ μ(y)` for `x ∈ B(y)`.
* `CoreLean.MultiscaleAverages.firstAverage`, `firstQ`, `CoreLean.SequenceOperators.firstQp`,
  `firstLift`: `Ũ = M(U)`, `Q₁`, `Q'₁` and `𝓛'` of the first step of run B, on the lattice `T^{(0)}`
  of run A.

## Implementation notes

* The relations do not use the domains of the sequences. The forms of the operators of a sequence
  (`Qseq`, `Qpseq`) are the composites `Q_j`, `Q'_j` read at the points of the layers, so (i) gives
  their comparison layer by layer.
* The sizes `nn h m (k + 1) (j + 1)` and `nn h m k j` are only propositionally equal; the forms are
  transported by `Form0.castₗ` and `Form1.castₗ` (`Core/SequenceOperatorsCast.lean`).
* (iii) holds for every configuration, not only for a small one: `Ad_g⁻¹ Ad_g = 1`, and the trace is
  invariant under conjugation.

* **What is missing of (iv).** Only the numbers `𝖺_n` are treated. It is not stated here that the
  coefficient of the scalar constraint form on the layer at the shell `n` is `𝖺_n` in run A and
  `𝖺_{n+1}` in run B, nor that the coefficient of the constraint form of the `1`-forms is `𝖺` on
  every layer: both need the shells which the two runs share (`def:two-local-sequences`(i)), which
  are not yet formalised.

## References

* Supplement, `def:two-local-sequences`(iii), (iv), `lem:two-run-averages`.
* Core, `eq:composite-linear-part`, `def:relative-average-order`, `prop:relative-average`(iv),
  `eq:block-average`, `def:operators`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open RelativeAverage BlockPaths LatticePaths StraightExtension BlockHolonomies WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### One step, at one bond -/

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- **`Q(V) D_V λ = D_{M(V)} Q'(V) λ` at one bond** (Core `prop:relative-average`(iv)): at a bond
`(κ, y)` of `T^{(j+1)}` whose two blocks and loops are regular. `Qstep_D0L` is the case of a
configuration regular at every bond. -/
theorem Qstep_D0L_apply {inN : GLN → Prop} {log : GLN → Mat} (hj : j < k)
    {V : Config N (nn h m k j)} {κ : Fin 4} {y : Site (nn h m k (j + 1))}
    (hg : GoodAt V (up h m k j y) h) (hg' : GoodAt V (up h m k j (y + unit _ κ)) h)
    (hl : LoopsGood V (up h m k j y) κ h) (hin : LoopsIn inN V (up h m k j y) κ h)
    (hlog : ∀ W : GLN, inN W → log W = LogM (W : Mat)) (a : ℂ) (lam : Form0 N (nn h m k j)) :
    Qstep h m k j V (SequenceOperators.D0L a V lam) κ y =
      SequenceOperators.D0L (a * (2 * h + 1 : ℕ)) (Mcfg h m k inN log j V)
        (SequenceOperators.QpStep h m k j V lam) κ y := by
  have hplus : cPlus (up h m k j y) κ h = up h m k j (y + unit _ κ) :=
    cPlus_up hj y κ
  rw [Qstep_apply, D0L_eq_smul_Dfine, ContinuousLinearMap.map_smul,
    Qlin_D hg (hplus ▸ hg') hl, D0L_eq_smul_Dfine, Pi.smul_apply, Pi.smul_apply, smul_smul, mul_inv]
  simp only [Dfine, SequenceOperators.QpStep_apply, Mcfg_apply_eq_avgM_of_loopsIn hin hlog, hplus]

end MultiscaleAverages

/-! ### The block-constant lift of one step -/

namespace SequenceOperators

open MultiscaleAverages ConcretePairing

variable (h m k j : ℕ)

/-- **The transported block-constant lift of `0`-forms** of one step (Supplement,
`def:two-local-sequences`(iv)): `(𝓛'μ)(x) = Ad_{V(y, x)}⁻¹ μ(y)` for `x ∈ B(y)`
(`blockLift_apply_ofs`). It is written as a sum over the blocks, of which one contains `x`. -/
def blockLift (V : Config N (nn h m k j)) :
    Form0 N (nn h m k (j + 1)) →ₗ[ℂ] Form0 N (nn h m k j) where
  toFun μ s := ∑ p : Site (nn h m k (j + 1)) × Pts h,
    if ofs (up h m k j p.1) (offP h p.2) = s then
      Ad (trans V (up h m k j p.1) h p.2)⁻¹ (μ p.1) else 0
  map_add' μ μ' := by
    funext s
    simp only [Pi.add_apply, ← Finset.sum_add_distrib, Ad_add]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  map_smul' c μ := by
    funext s
    simp only [Pi.smul_apply, Finset.smul_sum, Ad_smul, RingHom.id_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp

variable {h m k j}

/-- `(𝓛'μ)(x) = Ad_{V(y, x)}⁻¹ μ(y)` at the point `x` of the block of `y`. -/
theorem blockLift_apply_ofs (hj : j < k) (V : Config N (nn h m k j))
    (μ : Form0 N (nn h m k (j + 1))) (y : Site (nn h m k (j + 1))) (x : Pts h) :
    blockLift h m k j V μ (ofs (up h m k j y) (offP h x)) =
      Ad (trans V (up h m k j y) h x)⁻¹ (μ y) := by
  change (∑ p : Site (nn h m k (j + 1)) × Pts h, _) = _
  rw [Finset.sum_eq_single (y, x) (fun p _ hp ↦ ite_eq_right fun e ↦ hp <|
    (RetainedUnit.blockDec_bijective h m k j hj).1 e) (by simp), ite_eq_left rfl]

/-- **`Q'(V) 𝓛' = 1`** (Supplement, `lem:two-run-averages`(iii)). -/
theorem QpStep_blockLift (hj : j < k) (V : Config N (nn h m k j))
    (μ : Form0 N (nn h m k (j + 1))) : QpStep h m k j V (blockLift h m k j V μ) = μ := by
  funext y
  simp only [QpStep_apply, blockAvg, blockLift_apply_ofs hj, ← Ad_mul, mul_inv_cancel, Ad_one,
    Finset.sum_const, Finset.card_univ, card_pts]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))), one_smul]

/-- **`⟨𝓛'μ, λ⟩ = ⟨μ, Q'(V)λ⟩`** (Supplement, `lem:two-run-averages`(iii)), for the pairings at the
spacings `a` and `La`. -/
theorem pairForm0_blockLift (hj : j < k) (V : Config N (nn h m k j)) (a : ℂ)
    (μ : Form0 N (nn h m k (j + 1))) (lam : Form0 N (nn h m k j)) :
    pairForm0 a (blockLift h m k j V μ) lam =
      pairForm0 (a * (2 * h + 1 : ℕ)) μ (QpStep h m k j V lam) := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ^ 4 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  simp only [pairForm0, wpair_apply]
  rw [← (RetainedUnit.blockDec_bijective h m k j hj).sum_comp
    fun z ↦ a ^ 4 * ntr (blockLift h m k j V μ z * lam z), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [blockLift_apply_ofs hj, ntr_Ad_mul, inv_inv, QpStep_apply, blockAvg, mul_smul_comm,
    ntr_smul]
  rw [mul_pow, mul_assoc, mul_inv_cancel_left₀ hL, ← Finset.mul_sum]
  simp only [ntr, Matrix.trace_sum, Finset.mul_sum]

end SequenceOperators

/-- The transport of a `0`-form for Core `eq:block-average` is substitution of the size. -/
theorem Form0.castₗ_eq_transport {n n' : ℕ} (e : n = n') (l : Form0 N n) :
    Form0.castₗ e l = (e ▸ l : Form0 N n') := by
  subst e
  rfl

/-! ### The first step of run B -/

namespace MultiscaleAverages

variable (h m k : ℕ)

/-- **The lattice `T^{(j)}` of run A is the lattice of the index `j + 1` of run B**, which has one
more step on the same torus. -/
theorem nn_succ_succ (j : ℕ) : nn h m (k + 1) (j + 1) = nn h m k j := by
  rw [nn, nn, Nat.add_sub_add_right]

variable {h m k} (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)

/-- **`Ũ = M(U)`**, the average of a configuration of the finest lattice `T^{(-1)}` of run B, as a
configuration of the finest lattice `T^{(0)}` of run A (Supplement,
`def:two-local-sequences`(iii)). -/
def firstAverage (U : Config N (nn h m (k + 1) 0)) : Config N (nn h m k 0) :=
  (Mcfg h m (k + 1) inN log 0 U).cast (nn_succ_succ h m k 0)

/-- **`Q₁ = Q(U)`**, the linear part of the relative average from `T^{(-1)}` to `T^{(0)}`
(Supplement, `def:two-local-sequences`(iv)). -/
def firstQ (U : Config N (nn h m (k + 1) 0)) :
    Form1 N (nn h m (k + 1) 0) →ₗ[ℂ] Form1 N (nn h m k 0) :=
  (Form1.castₗ (nn_succ_succ h m k 0)).toLinearMap ∘ₗ Qstep h m (k + 1) 0 U

theorem firstQ_apply (U : Config N (nn h m (k + 1) 0)) (A : Form1 N (nn h m (k + 1) 0)) :
    firstQ U A = Form1.castₗ (nn_succ_succ h m k 0) (Qstep h m (k + 1) 0 U A) := rfl

/-- A rule on fine sites evaluated at the coarse-grid site `Ly` commutes with transport
of the two lattice sizes (Core `def:relative-average-order`, `eq:block-average`). The
additional input `A` can be a site field or a bond field. -/
theorem cast_coarsen_apply {α : ℕ → Type*} {β : Type*} (h : ℕ)
    (F : ∀ n [NeZero n], Config N n → α n → Site n → β)
    {n₀ n₀' n₁ n₁' : ℕ} [NeZero n₀] [NeZero n₀'] (e₀ : n₀ = n₀') (e₁ : n₁ = n₁')
    (V : Config N n₀) (A : α n₀) (y : Site n₁') :
    F n₀ V A (fun ν ↦ (((2 * h + 1) * (y.cast e₁.symm ν).val : ℕ) : ZMod n₀)) =
      F n₀' (V.cast e₀) (e₀ ▸ A) (fun ν ↦ (((2 * h + 1) * (y ν).val : ℕ) : ZMod n₀')) := by
  subst e₀ e₁
  rfl

/-- Transport of a per-bond map of a configuration and a `1`-form at the coarse-grid sites.
This covers both the linear and logarithmic steps of Core `def:relative-average-order`. -/
theorem cast_coarsen (h : ℕ) (F : ∀ n [NeZero n], Config N n → Form1 N n → Site n → Fin 4 → Mat)
    {n₀ n₀' n₁ n₁' : ℕ} [NeZero n₀] [NeZero n₀'] (e₀ : n₀ = n₀') (e₁ : n₁ = n₁')
    (V : Config N n₀) (B : Form1 N n₀) :
    Form1.cast e₁ (fun μ (y : Site n₁) ↦
      F n₀ V B (fun ν ↦ (((2 * h + 1) * (y ν).val : ℕ) : ZMod n₀)) μ) =
    fun μ (y : Site n₁') ↦ F n₀' (V.cast e₀) (Form1.cast e₀ B)
      (fun ν ↦ (((2 * h + 1) * (y ν).val : ℕ) : ZMod n₀')) μ := by
  funext μ y
  rw [Form1.cast_apply_eq]
  exact congrFun (cast_coarsen_apply (α := Form1 N) h F e₀ e₁ V B y) μ

/-- The average `M` of a step depends on the lattices only through their sizes. -/
theorem Mcfg_succ_cast (j : ℕ) (V : Config N (nn h m (k + 1) (j + 1))) :
    (Mcfg h m (k + 1) inN log (j + 1) V).cast (nn_succ_succ h m k (j + 1)) =
      Mcfg h m k inN log j (V.cast (nn_succ_succ h m k j)) := by
  funext μ y
  rw [Config.cast_apply_eq]
  exact cast_coarsen_apply (α := fun _ ↦ Unit) h
    (fun _ _ W _ x ↦ AverageHolo.avgG inN log W x μ h (2 * h + 1))
    _ (nn_succ_succ h m k (j + 1)) V () y

/-- The linear part `Q(V)` of a step depends on the lattices only through their sizes. -/
theorem castₗ_Qstep_succ (j : ℕ) (V : Config N (nn h m (k + 1) (j + 1)))
    (A : Form1 N (nn h m (k + 1) (j + 1))) :
    Form1.castₗ (nn_succ_succ h m k (j + 1)) (Qstep h m (k + 1) (j + 1) V A) =
      Qstep h m k j (V.cast (nn_succ_succ h m k j)) (Form1.castₗ (nn_succ_succ h m k j) A) :=
  cast_coarsen h (fun _ _ W B x μ ↦ Qlin W x μ h B) _ _ V A

/-- **`M^{j+1}_B(U) = M^j_A(Ũ)`** (Supplement, the proof of `lem:two-run-averages`(i)). -/
theorem Mpow_succ_cast (U : Config N (nn h m (k + 1) 0)) :
    ∀ j, (Mpow h m (k + 1) inN log U (j + 1)).cast (nn_succ_succ h m k j) =
      Mpow h m k inN log (firstAverage inN log U) j
  | 0 => rfl
  | j + 1 => by rw [Mpow, Mcfg_succ_cast, Mpow_succ_cast U j, Mpow]

/-- **`Q^B_{n+1}(U) = Q^A_n(Ũ) Q₁`** (Supplement, `lem:two-run-averages`(i)), on the lattice
`T^{(n)}` of run A. For `n = 0`, `Q^A_0 = 1`. -/
theorem castₗ_Qcomp_succ (U : Config N (nn h m (k + 1) 0)) (A : Form1 N (nn h m (k + 1) 0)) :
    ∀ n, Form1.castₗ (nn_succ_succ h m k n) (Qcomp h m (k + 1) inN log U (n + 1) A) =
      Qcomp h m k inN log (firstAverage inN log U) n (firstQ U A)
  | 0 => rfl
  | n + 1 => by
    rw [Qcomp_succ, LinearMap.comp_apply, castₗ_Qstep_succ, castₗ_Qcomp_succ U A n,
      Mpow_succ_cast, Qcomp_succ, LinearMap.comp_apply]

end MultiscaleAverages

namespace SequenceOperators

open MultiscaleAverages ConcretePairing

variable {h m k : ℕ} (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)

/-- **`Q'₁ = Q'(U)`**, the block average from `T^{(-1)}` to `T^{(0)}` (Supplement,
`def:two-local-sequences`(iv)). -/
def firstQp (U : Config N (nn h m (k + 1) 0)) :
    Form0 N (nn h m (k + 1) 0) →ₗ[ℂ] Form0 N (nn h m k 0) :=
  (Form0.castₗ (nn_succ_succ h m k 0)).toLinearMap ∘ₗ QpStep h m (k + 1) 0 U

theorem firstQp_apply (U : Config N (nn h m (k + 1) 0)) (lam : Form0 N (nn h m (k + 1) 0)) :
    firstQp U lam = Form0.castₗ (nn_succ_succ h m k 0) (QpStep h m (k + 1) 0 U lam) := rfl

/-- **`𝓛'`**, the transported block-constant lift of `0`-forms from `T^{(0)}` to `T^{(-1)}`
(Supplement, `def:two-local-sequences`(iv)). -/
def firstLift (U : Config N (nn h m (k + 1) 0)) :
    Form0 N (nn h m k 0) →ₗ[ℂ] Form0 N (nn h m (k + 1) 0) :=
  blockLift h m (k + 1) 0 U ∘ₗ (Form0.castₗ (nn_succ_succ h m k 0)).symm.toLinearMap

theorem firstLift_apply (U : Config N (nn h m (k + 1) 0)) (μ : Form0 N (nn h m k 0)) :
    firstLift U μ = blockLift h m (k + 1) 0 U ((Form0.castₗ (nn_succ_succ h m k 0)).symm μ) := rfl

/-- The block average `Q'(V)` of a step depends on the lattices only through their sizes. -/
theorem castₗ_QpStep_succ (j : ℕ) (V : Config N (nn h m (k + 1) (j + 1)))
    (lam : Form0 N (nn h m (k + 1) (j + 1))) :
    Form0.castₗ (nn_succ_succ h m k (j + 1)) (QpStep h m (k + 1) (j + 1) V lam) =
      QpStep h m k j (V.cast (nn_succ_succ h m k j)) (Form0.castₗ (nn_succ_succ h m k j) lam) := by
  funext y
  rw [Form0.castₗ_eq_transport (nn_succ_succ h m k j)]
  exact cast_coarsen_apply (α := Form0 N) h (fun _ _ W l x ↦ blockAvg W l x h)
    _ (nn_succ_succ h m k (j + 1)) V lam y

/-- **`Q'^B_{n+1}(U) = Q'^A_n(Ũ) Q'₁`** (Supplement, `lem:two-run-averages`(i)), on the lattice
`T^{(n)}` of run A. -/
theorem castₗ_Qpcomp_succ (U : Config N (nn h m (k + 1) 0)) (lam : Form0 N (nn h m (k + 1) 0)) :
    ∀ n, Form0.castₗ (nn_succ_succ h m k n) (Qpcomp h m (k + 1) inN log U (n + 1) lam) =
      Qpcomp h m k inN log (firstAverage inN log U) n (firstQp U lam)
  | 0 => rfl
  | n + 1 => by
    rw [Qpcomp_succ, LinearMap.comp_apply, castₗ_QpStep_succ, castₗ_Qpcomp_succ U lam n,
      Mpow_succ_cast, Qpcomp_succ, LinearMap.comp_apply]

variable {inN log}

/-- **`Q₁ D_U λ = D_Ũ Q'₁ λ`** (Supplement, `lem:two-run-averages`(ii)), with the differences of
`T^{(-1)}` at the spacing `a` on the left and of `T^{(0)}` at the spacing `La` on the right, at a
bond of `T^{(0)}` where the average of `U` is regular. The bond is the bond `(κ, y)` of the lattice
of the index `1` of run B, read on the lattice of run A. -/
theorem firstQ_D0L_apply {U : Config N (nn h m (k + 1) 0)} {κ : Fin 4}
    {y : Site (nn h m (k + 1) 1)} (hg : GoodAt U (up h m (k + 1) 0 y) h)
    (hg' : GoodAt U (up h m (k + 1) 0 (y + unit _ κ)) h)
    (hl : LoopsGood U (up h m (k + 1) 0 y) κ h) (hin : LoopsIn inN U (up h m (k + 1) 0 y) κ h)
    (hlog : ∀ W : GLN, inN W → log W = LogM (W : Mat)) (a : ℂ)
    (lam : Form0 N (nn h m (k + 1) 0)) :
    firstQ U (D0L a U lam) κ (y.cast (nn_succ_succ h m k 0)) =
      D0L (a * (2 * h + 1 : ℕ)) (firstAverage inN log U) (firstQp U lam) κ
        (y.cast (nn_succ_succ h m k 0)) := by
  rw [firstAverage, D0L_cast, firstQp_apply, LinearEquiv.arrowCongr_apply,
    LinearEquiv.symm_apply_apply, firstQ_apply]
  rw [Form1.castₗ_apply, Form1.castₗ_apply, Form1.cast_apply_cast, Form1.cast_apply_cast]
  exact Qstep_D0L_apply (Nat.succ_pos k) hg hg' hl hin hlog a lam

/-- **`Q₁ D_U λ = D_Ũ Q'₁ λ` for small plaquettes** (Supplement, `lem:two-run-averages`(ii)): the
regularity assumed in `firstQ_D0L_apply` holds for a gauge field whose plaquettes in the two blocks
of the bond are at most `ω`, with `2^{12} √N L² ω ≤ 1` and `4 √N L² ω ≤ r`; the average is taken in
the ball of the radius `r`. -/
theorem firstQ_D0L_apply_of_plaqBoundHS {U : Config N (nn h m (k + 1) 0)} (hU : U.IsGaugeField)
    {κ : Fin 4} {y : Site (nn h m (k + 1) 1)} {ω r : ℝ} (hω : 0 ≤ ω)
    (hP : PlaqBoundHS U (RegB (up h m (k + 1) 0 y) h ∪
      RegB (up h m (k + 1) 0 (y + unit _ κ)) h) ω)
    (hc : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * ω ≤ 1)
    (hr : Real.sqrt N * (4 * (2 * h + 1) ^ 2 * ω) ≤ r)
    (hlog : ∀ W : GLN, Average.InBall r W → log W = LogM (W : Mat)) (a : ℂ)
    (lam : Form0 N (nn h m (k + 1) 0)) :
    firstQ U (D0L a U lam) κ (y.cast (nn_succ_succ h m k 0)) =
      D0L (a * (2 * h + 1 : ℕ)) (firstAverage (Average.InBall r) log U) (firstQp U lam) κ
        (y.cast (nn_succ_succ h m k 0)) := by
  have hplus : cPlus (up h m (k + 1) 0 y) κ h = up h m (k + 1) 0 (y + unit _ κ) :=
    cPlus_up (Nat.succ_pos k) y κ
  have hs : 0 ≤ Real.sqrt N * (2 * h + 1) ^ 2 * ω := by positivity
  exact firstQ_D0L_apply
    (goodAt_of_plaqBoundHS hU (hP.mono Set.subset_union_left le_rfl) hc)
    (goodAt_of_plaqBoundHS hU (hP.mono Set.subset_union_right le_rfl) hc)
    (loopsGood_of_plaqBoundHS hU (by rwa [hplus]) (by nlinarith))
    (fun x Γ Γ' ↦ (loopsIn_of_plaqBoundHS hU hω (by rwa [hplus]) x Γ Γ').trans hr) hlog a lam

/-- **`Q'₁ 𝓛' = 1`** (Supplement, `lem:two-run-averages`(iii)). -/
theorem firstQp_firstLift (U : Config N (nn h m (k + 1) 0)) (μ : Form0 N (nn h m k 0)) :
    firstQp U (firstLift U μ) = μ := by
  rw [firstQp_apply, firstLift_apply, QpStep_blockLift (Nat.succ_pos k),
    LinearEquiv.apply_symm_apply]

/-- **`⟨𝓛'μ, λ⟩_B = ⟨μ, Q'₁λ⟩_A`** (Supplement, `lem:two-run-averages`(iii)). -/
theorem pairForm0_firstLift (U : Config N (nn h m (k + 1) 0)) (a : ℂ) (μ : Form0 N (nn h m k 0))
    (lam : Form0 N (nn h m (k + 1) 0)) :
    pairForm0 a (firstLift U μ) lam = pairForm0 (a * (2 * h + 1 : ℕ)) μ (firstQp U lam) := by
  rw [firstLift_apply, pairForm0_blockLift (Nat.succ_pos k), firstQp_apply,
    ← pairForm0_cast (nn_succ_succ h m k 0)]
  rfl

/-- **`𝓛' = Q'₁ᵀ`** (Supplement, `lem:two-run-averages`(iii)), the transpose for the pairings of the
two lattices, with the weights `a⁴` and `(La)⁴`. -/
theorem firstLift_eq_transpose (U : Config N (nn h m (k + 1) 0)) {a : ℝ} (ha : 0 < a) :
    firstLift U = transpose (pairForm0 (a : ℂ)) (pairForm0 ((a : ℂ) * (2 * h + 1 : ℕ)))
      (pairForm0_nondegenerate ha) (firstQp U) :=
  transpose_unique _ _ _ _ _ (pairForm0_firstLift U a)

/-! ### The coefficients of the constraint forms -/

/-- The recursion of `𝖺_n` (Core `def:operators`(i)) in the form
`1/𝖺_{n+2} = 1/𝖺 + L⁻²/𝖺_{n+1}`. -/
theorem inv_aseq_succ {aa : ℝ} (ha : 0 < aa) {L : ℕ} (n : ℕ) :
    (aseq aa L (n + 2))⁻¹ = aa⁻¹ + ((L : ℝ) ^ 2)⁻¹ * (aseq aa L (n + 1))⁻¹ := by
  have := aseq_pos ha L (n + 1)
  rw [aseq, inv_div]
  field_simp
  ring

/-- `1/𝖺_{n+2} - 1/𝖺_{n+1} = 𝖺⁻¹ L^{-2(n+1)}` (Supplement, the proof of
`lem:two-run-averages`(iv)). -/
theorem inv_aseq_succ_sub {aa : ℝ} (ha : 0 < aa) (L : ℕ) :
    ∀ n, (aseq aa L (n + 2))⁻¹ - (aseq aa L (n + 1))⁻¹ = aa⁻¹ * ((L : ℝ) ^ (2 * (n + 1)))⁻¹
  | 0 => by
    rw [inv_aseq_succ ha]
    simp only [aseq]
    ring
  | n + 1 => by
    have ih := inv_aseq_succ_sub ha L n
    rw [inv_aseq_succ ha (n + 1)]
    nth_rw 2 [inv_aseq_succ ha n]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ih, show 2 * (n + 1 + 1) = 2 + 2 * (n + 1) by ring,
      pow_add, mul_inv]
    ring

/-- `𝖺_n ≤ 𝖺`. -/
theorem aseq_le {aa : ℝ} (ha : 0 < aa) (L : ℕ) : ∀ n, aseq aa L n ≤ aa
  | 0 | 1 => le_rfl
  | n + 2 => by
    rw [← inv_le_inv₀ ha (aseq_pos ha L _), inv_aseq_succ ha]
    have := aseq_pos ha L (n + 1)
    exact le_add_of_nonneg_right (by positivity)

/-- `𝖺_n - 𝖺_{n+1} = 𝖺_n 𝖺_{n+1} 𝖺⁻¹ L^{-2n}` for `n ≥ 1` (Supplement, the proof of
`lem:two-run-averages`(iv)). -/
theorem aseq_sub_aseq_succ {aa : ℝ} (ha : 0 < aa) (L : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    aseq aa L n - aseq aa L (n + 1) =
      aseq aa L n * (aseq aa L (n + 1) * aa⁻¹) * ((L : ℝ) ^ (2 * n))⁻¹ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h₁ := (aseq_pos ha L (n + 1)).ne'
  have h₂ := (aseq_pos ha L (n + 2)).ne'
  rw [mul_assoc, mul_assoc, ← inv_aseq_succ_sub ha L n, mul_sub, mul_inv_cancel₀ h₂, mul_sub,
    mul_one, mul_left_comm, mul_inv_cancel₀ h₁, mul_one]

/-- **`0 ≤ 𝖺_n - 𝖺_{n+1}`** (Supplement, `lem:two-run-averages`(iv)). -/
theorem aseq_succ_le {aa : ℝ} (ha : 0 < aa) (L : ℕ) : ∀ n, aseq aa L (n + 1) ≤ aseq aa L n
  | 0 => le_rfl
  | n + 1 => by
    have h₁ := aseq_pos ha L (n + 1)
    have h₂ := aseq_pos ha L (n + 2)
    rw [← sub_nonneg, aseq_sub_aseq_succ ha L (Nat.succ_pos n)]
    positivity

/-- **`𝖺_n - 𝖺_{n+1} ≤ 𝖺_n L^{-2n}`** for `n ≥ 1` (Supplement, `lem:two-run-averages`(iv)). It holds
for `n = 0` too, where `𝖺₀ = 𝖺₁`. -/
theorem aseq_sub_aseq_succ_le {aa : ℝ} (ha : 0 < aa) (L : ℕ) (n : ℕ) :
    aseq aa L n - aseq aa L (n + 1) ≤ aseq aa L n * ((L : ℝ) ^ (2 * n))⁻¹ := by
  have h₁ := aseq_pos ha L n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [aseq] using ha.le
  · rw [aseq_sub_aseq_succ ha L hn]
    gcongr
    exact mul_le_of_le_one_right h₁.le (mul_inv_le_one_of_le₀ (aseq_le ha L _) ha.le)

end SequenceOperators

end CoreLean
