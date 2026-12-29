module

public import CoreLean.RetainedGaugeTruncation
public import CoreLean.WilsonLoop.Core.PairingReindex
public import CoreLean.WilsonLoop.Core.TorusDilation

/-!
# The dilation of a sequence of domains — `SeqDom.IsDilation`, the transport of the index sets

A sequence of domains of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:sequence`;
upstream's `CoreLean.Lattices.SeqDom`) records the side `ℓ_𝕋 = 2L^{m_𝕋}` of the torus and the
number `k` of scales in the units `a_k = 1`, with the spacings `a_j = L^{j-k}`.  The same physical
sequence read in the units of another scale has `(k', m_𝕋')` with `m_𝕋' + k' = m_𝕋 + k`: the
fine lattice is the same, and every length (`ℓ_𝕋`, `a_j`, `a₀`, the spacings `a_c`, `a_y` of the
bonds of the layers and of the points of `𝐁`) is multiplied by `λ = L^{k-k'}`.  This is the change
of units of [WL] (the proof of `lem:infinite-volume`: the units of each step `n` are those in which
`a_n = 1`).  The Supplement (the proof of `S-prop:gaussian-total`) uses it to compare the moment of
the level `j + 1` on the torus of the step `n + 1` with the coefficient of the step `j + 1`
(`λ = L^{n-j}`).

This file defines the relation and transports the index sets of upstream's operators along it.

## Main definitions

* `CoreLean.Lattices.SeqDom.dilation S S'`: the dilation of the torus of `S` onto the torus of
  `S'` (`CoreLean.Lattices.torDilate`), with the factor `S.dilationFactor S' = ℓ_𝕋' / ℓ_𝕋`.
* `CoreLean.Lattices.SeqDom.IsDilation S S'`: `S'` is `S` in other units: the same `L`, block size
  and separation, `m_𝕋' + k' = m_𝕋 + k`, and `Ω'_j` the dilation of `Ω_j` for every `j`.
* `CoreLean.Lattices.SeqDom.IsDilation.lbondEquiv`, `bptEquiv`: the bonds of the layers
  (`SequenceIndex.LBond`) and the points of `𝐁` (`SequenceIndex.BPt`) of `S` and of `S'`, the scale
  kept and the point dilated; their inverses are the transports back (`lbondEquiv_symm`,
  `bptEquiv_symm`, `symm_lbondEquiv_lbondEquiv`, `symm_bptEquiv_bptEquiv`).

## Main statements

* `IsDilation.refl`, `IsDilation.symm`, `IsDilation.trans`: an equivalence relation.
* `SeqDom.dilationFactor_pos`, `SeqDom.ofReal_dilationFactor_ne_zero`,
  `SeqDom.ofReal_dilationFactor_sq_ne_zero`: the factor is positive, and it and its square are
  nonzero as complex numbers.
* `IsDilation.factor_eq`, `IsDilation.sp_eq`, `IsDilation.a0_eq`: the factor is `L^{k-k'}`, and
  every spacing is multiplied by it.
* `IsDilation.ac_lbondEquiv`, `IsDilation.ay_bptEquiv`: the spacings `a_c`, `a_y` are multiplied
  by it; `IsDilation.pairLB_comp_symm`, `IsDilation.pairB_comp_symm`: the pairings
  `Σ_c a_c⁴ tr μ(c) ν(c)` and `Σ_y a_y⁴ tr μ(y) ν(y)` of the transported functions are `λ⁴` times
  the pairings.
* `IsDilation.nn_eq`, `IsDilation.N0_eq`: the lattices `T^{(j)}`, `j ≤ k, k'`, in their own units
  (upstream's `Site (nn …)`) have the same sizes; `IsDilation.dilation_emb`: the dilation of the
  point of a fine site is the point of the transported site; `IsDilation.crd_dilation`,
  `IsDilation.crd_lbondEquiv`, `IsDilation.crd_bptEquiv`: upstream's coordinates `crd` commute
  with the dilation, up to the transport of the sites along `nn_eq`.
* `IsDilation.truncate`, `IsDilation.oldSeq`: truncating after an order (the old sequence of a
  step, upstream's `RetainedUnit.oldSeq`) commutes with the dilation.

## Implementation notes

* **A relation, not a construction.**  The two sequences of the application are given (the
  sequences on the tori of two `Scales`, `DomainSeq.toSeqDom`), and their fields `k`, `m_𝕋` agree
  with `k - d`, `m_𝕋 + d` only propositionally (`n + 1 - (n - j)` against `j + 1`).  A function
  `S ↦ S.dilate d` would therefore be equal to the second sequence only through heterogeneous
  equalities of the domains, which live on tori of propositionally equal sides.  The relation
  `IsDilation S S'` takes both sequences as they are; it is symmetric, and its index maps are
  explicit equivalences with `simp` lemmas.
* **The sizes.**  The lattices `T^{(j)}` in their own units, `Site (nn (hS S) m_𝕋 k j)`, have
  the same sizes on the two sequences for `j ≤ k, k'` (`nn_eq`), equal only propositionally; the
  sites, configurations and forms are transported along these equalities by `Site.cast`,
  `Config.cast`, `Form1.cast` (`Lattice/ConfigCast.lean`), the pattern of
  `Core/UnitFormDataCast.lean`.  The bonds and the points of `𝐁`, whose types depend on the torus,
  are transported by the equivalences.
* **The consumers.**  The covariance of upstream's operators of a sequence (`Qseq`, `QseqStar`,
  the pair operators of `def:landau-operators`) is stated with these transports: an operator `X` of
  degree `δ` should satisfy `X_{S'}(U.cast, A.cast) (h.lbondEquiv c) = λ^δ X_S(U, A) c`, and its
  transpose is handled by `pairLB_comp_symm` (the weights scale by `λ⁴`).

## References

* Core, `def:lattices`, `def:sequence`, `def:operators`.
* [WL], the proof of `lem:infinite-volume` (the change of units); ledger rows 430, 1020, 1260.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages MultiscaleAverages ConcretePairing

namespace Lattices.SeqDom

variable (S S' S'' : SeqDom)

/-- The side `ℓ_𝕋 = 2L^{m_𝕋}` of the torus of a sequence is not zero. -/
theorem ellT_ne_zero : ellT S.L S.mT ≠ 0 :=
  (Fact.out : 0 < ellT S.L S.mT).ne'

/-- **The dilation of the torus of `S` onto the torus of `S'`**, `z ↦ (ℓ_𝕋' / ℓ_𝕋) z`. -/
def dilation : Tor (ellT S.L S.mT) ≃+ Tor (ellT S'.L S'.mT) :=
  torDilate _ _ S.ellT_ne_zero S'.ellT_ne_zero

/-- The factor `ℓ_𝕋' / ℓ_𝕋` of the dilation of the torus of `S` onto the torus of `S'`. -/
def dilationFactor : ℝ := (ellT S.L S.mT)⁻¹ * ellT S'.L S'.mT

/-- The factor of a dilation is positive. -/
theorem dilationFactor_pos : 0 < S.dilationFactor S' := by
  have := (Fact.out : 0 < ellT S.L S.mT)
  have := (Fact.out : 0 < ellT S'.L S'.mT)
  unfold dilationFactor
  positivity

/-- The factor of a dilation, as a complex number, is not zero. -/
theorem ofReal_dilationFactor_ne_zero : (S.dilationFactor S' : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (S.dilationFactor_pos S').ne'

/-- The square of the factor of a dilation, as a complex number, is not zero. -/
theorem ofReal_dilationFactor_sq_ne_zero : (S.dilationFactor S' : ℂ) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (S.ofReal_dilationFactor_ne_zero S')

/-- The inverse of the dilation of the torus of `S` onto that of `S'` is the dilation back. -/
@[simp]
theorem dilation_symm : (S.dilation S').symm = S'.dilation S :=
  torDilate_symm _ _

/-- The dilation back undoes the dilation. -/
@[simp]
theorem dilation_apply_dilation (z : Tor (ellT S.L S.mT)) :
    S'.dilation S (S.dilation S' z) = z := by
  simpa using (S.dilation S').symm_apply_apply z

/-- The dilations compose. -/
@[simp]
theorem dilation_trans : (S.dilation S').trans (S'.dilation S'') = S.dilation S'' :=
  torDilate_trans _ _ _

/-- The dilation multiplies the norm by the factor. -/
theorem norm_dilation (z : Tor (ellT S.L S.mT)) :
    ‖S.dilation S' z‖ = S.dilationFactor S' * ‖z‖ :=
  (norm_torDilate _ _ z).trans (by rw [← dilationFactor, abs_of_pos (S.dilationFactor_pos S')])

/-- The dilation multiplies the distance by the factor. -/
theorem dist_dilation (z w : Tor (ellT S.L S.mT)) :
    dist (S.dilation S' z) (S.dilation S' w) = S.dilationFactor S' * dist z w :=
  (dist_torDilate _ _ z w).trans (by rw [← dilationFactor, abs_of_pos (S.dilationFactor_pos S')])

/-- The lattice `T^{(j)}` lies in the fine lattice `T^{(0)}`. -/
-- Upstream's `SFBounds.T_zero_of_mem` states the same for `j ≤ k`, in a file far down the
-- import tree; this form has no bound on `j` and needs only `LatticesTorus`.
theorem TL_subset_TL_zero (j : ℕ) : S.TL j ⊆ S.TL 0 := by
  have e := sp_sub (L := S.L) (k := S.k) j j le_rfl
  rw [Nat.sub_self] at e
  exact lat_subset e

variable {S} in
/-- A sequence has no domain beyond its last scale: a point of `Ω_j` has `j ≤ k`. -/
theorem le_k_of_mem_Ω {j : ℕ} {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.Ω j) : j ≤ S.k := by
  by_contra h
  rw [S.Ω_top j (by omega)] at hy
  exact hy

/-- **`S'` is the sequence `S` in other units** (the change of units of [WL], the proof of
`lem:infinite-volume`): the same blocking factor `L`, block size `M = L^{m_M}` and separation `R`,
the same fine lattice (`m_𝕋' + k' = m_𝕋 + k`), and the domain `Ω'_j` the dilation of `Ω_j` for every
`j`.  Every length is then multiplied by `λ = L^{k-k'}` (`IsDilation.factor_eq`). -/
structure IsDilation : Prop where
  /-- The same blocking factor. -/
  L_eq : S'.L = S.L
  /-- The same fine lattice, with `2L^{m_𝕋 + k}` points per side. -/
  mT_add_k : S'.mT + S'.k = S.mT + S.k
  /-- The same block size `M = L^{m_M}`. -/
  mM_eq : S'.mM = S.mM
  /-- The same separation. -/
  R_eq : S'.R = S.R
  /-- The domains are the dilations of the domains. -/
  Ω_eq : ∀ j, S'.Ω j = S.dilation S' '' S.Ω j

namespace IsDilation

/-- A sequence is a dilation of itself. -/
protected theorem refl : S.IsDilation S where
  L_eq := rfl
  mT_add_k := rfl
  mM_eq := rfl
  R_eq := rfl
  Ω_eq j := by simp [dilation]

variable {S S' S''}

/-- If `S'` is a dilation of `S`, then `S` is a dilation of `S'`. -/
protected theorem symm (h : S.IsDilation S') : S'.IsDilation S where
  L_eq := h.L_eq.symm
  mT_add_k := h.mT_add_k.symm
  mM_eq := h.mM_eq.symm
  R_eq := h.R_eq.symm
  Ω_eq j := by
    rw [h.Ω_eq, ← dilation_symm]
    exact ((S.dilation S').toEquiv.symm_image_image _).symm

/-- Dilations compose. -/
protected theorem trans (h : S.IsDilation S') (h' : S'.IsDilation S'') : S.IsDilation S'' where
  L_eq := h'.L_eq.trans h.L_eq
  mT_add_k := h'.mT_add_k.trans h.mT_add_k
  mM_eq := h'.mM_eq.trans h.mM_eq
  R_eq := h'.R_eq.trans h.R_eq
  Ω_eq j := by
    rw [h'.Ω_eq, h.Ω_eq, image_image, ← dilation_trans S S' S'']
    rfl

variable (h : S.IsDilation S')
include h

/-! ### The lengths -/

/-- `L^{m_𝕋'} L^{k'} = L^{m_𝕋} L^k`, the identity behind the scaling of the lengths. -/
theorem pow_mT_mul_pow_k :
    (S.L : ℝ) ^ S'.mT * (S.L : ℝ) ^ S'.k = (S.L : ℝ) ^ S.mT * (S.L : ℝ) ^ S.k := by
  rw [← pow_add, ← pow_add, h.mT_add_k]

/-- **The factor of a dilation is `L^{k-k'}`.** -/
theorem factor_eq : S.dilationFactor S' = (S.L : ℝ) ^ ((S.k : ℤ) - S'.k) := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  have key := h.pow_mT_mul_pow_k
  rw [dilationFactor, ellT, ellT, h.L_eq, zpow_sub₀ hL, zpow_natCast, zpow_natCast]
  field_simp
  linear_combination key

/-- **The dilation multiplies the spacings `a_j` by the factor.** -/
theorem sp_eq (j : ℕ) : sp S'.L S'.k j = S.dilationFactor S' * sp S.L S.k j := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  have key := h.pow_mT_mul_pow_k
  rw [dilationFactor, ellT, ellT, sp, sp, eta, eta, h.L_eq]
  field_simp
  linear_combination -key

/-- The dilation multiplies the fine spacing `a₀ = L^{-k}` by the factor. -/
theorem eta_eq : eta S'.L S'.k = S.dilationFactor S' * eta S.L S.k := by
  simpa [sp] using h.sp_eq 0

/-- The dilation multiplies upstream's fine spacing `a₀` of a sequence by the factor. -/
theorem a0_eq : a0 S' = S.dilationFactor S' * a0 S :=
  h.eta_eq

/-! ### The domains and the lattices -/

/-- A point lies in `Ω_j` if and only if its dilation lies in `Ω'_j`. -/
@[simp]
theorem dilation_mem_Ω_iff {j : ℕ} {y : Tor (ellT S.L S.mT)} :
    S.dilation S' y ∈ S'.Ω j ↔ y ∈ S.Ω j := by
  rw [h.Ω_eq]
  exact (S.dilation S').injective.mem_set_image

/-- A point of `Ω_j` has `j ≤ k'`: the domains of `S` beyond the last scale of `S'` are empty. -/
theorem le_k_of_mem_Ω {j : ℕ} {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.Ω j) : j ≤ S'.k :=
  SeqDom.le_k_of_mem_Ω (h.dilation_mem_Ω_iff.2 hy)

/-- A point lies in `T^{(j)}` if and only if its dilation lies in `T'^{(j)}`. -/
@[simp]
theorem dilation_mem_TL_iff {j : ℕ} {y : Tor (ellT S.L S.mT)} :
    S.dilation S' y ∈ S'.TL j ↔ y ∈ S.TL j := by
  change S.dilation S' y ∈ Lat _ (sp S'.L S'.k j) ↔ y ∈ Lat _ (sp S.L S.k j)
  rw [h.sp_eq, dilationFactor]
  exact torDilate_mem_Lat_iff _ _

/-- The dilation maps the vector `a_j e_μ` to the vector `a'_j e_μ`. -/
@[simp]
theorem dilation_step (j : ℕ) (μ : Fin 4) : S.dilation S' (step S j μ) = step S' j μ := by
  funext ν
  by_cases hν : ν = μ
  · simp only [dilation, torDilate_apply, step, hν, ↓reduceIte, AddCircle.equivAddCircle_apply_mk,
      h.sp_eq, dilationFactor]
    congr 1
    ring
  · simp [dilation, step, hν]

/-- A point lies in the layer `Γ_j` if and only if its dilation lies in `Γ'_j`. -/
@[simp]
theorem dilation_mem_Γ_iff {j : ℕ} {y : Tor (ellT S.L S.mT)} :
    S.dilation S' y ∈ S'.Γ j ↔ y ∈ S.Γ j := by
  simp only [Γ, mem_sdiff, mem_inter_iff, h.dilation_mem_Ω_iff, h.dilation_mem_TL_iff]

/-- `(j, y)` lies in the determining set `𝐁` if and only if `(j, λ y)` lies in `𝐁'`. -/
theorem mem_detSet_iff {j : ℕ} {y : Tor (ellT S.L S.mT)} :
    (j, S.dilation S' y) ∈ S'.detSet ↔ (j, y) ∈ S.detSet := by
  simp only [detSet, mem_ofPred_eq, h.dilation_mem_Γ_iff]
  exact ⟨fun hy ↦ ⟨SeqDom.le_k_of_mem_Ω hy.2.1.1, hy.2⟩,
    fun hy ↦ ⟨h.le_k_of_mem_Ω hy.2.1.1, hy.2⟩⟩

/-- **`(j, y, μ)` is a bond of the layer `Γ_j` if and only if `(j, λ y, μ)` is a bond of
`Γ'_j`.** -/
theorem isLayerBond_iff {j : ℕ} {y : Tor (ellT S.L S.mT)} {μ : Fin 4} :
    IsLayerBond S' (j, S.dilation S' y, μ) ↔ IsLayerBond S (j, y, μ) := by
  simp only [IsLayerBond, ← h.dilation_step, ← map_add, h.dilation_mem_Ω_iff,
    h.dilation_mem_TL_iff]
  have hk {j' : ℕ} (hj : y ∈ S.Ω j' ∨ y + step S j' μ ∈ S.Ω j') : j' ≤ S.k ∧ j' ≤ S'.k := by
    rcases hj with hj | hj
    exacts [⟨SeqDom.le_k_of_mem_Ω hj, h.le_k_of_mem_Ω hj⟩,
      ⟨SeqDom.le_k_of_mem_Ω hj, h.le_k_of_mem_Ω hj⟩]
  exact ⟨fun hb ↦ ⟨(hk hb.2.2.1).1, hb.2⟩, fun hb ↦ ⟨(hk hb.2.2.1).2, hb.2⟩⟩

/-! ### The bonds of the layers and the points of `𝐁` -/

/-- **The bonds of the layers of a sequence and of its dilation**: `(j, y, μ) ↦ (j, λ y, μ)`. -/
def lbondEquiv : LBond S ≃ LBond S' where
  toFun c := ⟨(c.1.1, S.dilation S' c.1.2.1, c.1.2.2), h.isLayerBond_iff.2 c.2⟩
  invFun c := ⟨(c.1.1, S'.dilation S c.1.2.1, c.1.2.2), h.isLayerBond_iff.1 (by
    rw [dilation_apply_dilation]
    exact c.2)⟩
  left_inv c := Subtype.ext <| Prod.ext rfl <| Prod.ext (dilation_apply_dilation _ _ _) rfl
  right_inv c := Subtype.ext <| Prod.ext rfl <| Prod.ext (dilation_apply_dilation _ _ _) rfl

@[simp]
theorem lbondEquiv_val (c : LBond S) :
    (h.lbondEquiv c).1 = (c.1.1, S.dilation S' c.1.2.1, c.1.2.2) :=
  rfl

@[simp]
theorem lbondEquiv_symm_val (c : LBond S') :
    (h.lbondEquiv.symm c).1 = (c.1.1, S'.dilation S c.1.2.1, c.1.2.2) :=
  rfl

/-- The inverse of the transport of the bonds is the transport back. -/
@[simp]
theorem lbondEquiv_symm : h.lbondEquiv.symm = h.symm.lbondEquiv :=
  Equiv.ext fun _ ↦ Subtype.ext rfl

/-- The transport back of a transported bond is the bond. -/
@[simp]
theorem symm_lbondEquiv_lbondEquiv (c : LBond S) : h.symm.lbondEquiv (h.lbondEquiv c) = c := by
  rw [← h.lbondEquiv_symm, Equiv.symm_apply_apply]

/-- The dilation keeps the scale of a bond of the layers. -/
@[simp]
theorem scale_lbondEquiv (c : LBond S) : (h.lbondEquiv c).scale = c.scale :=
  rfl

/-- **The dilation multiplies the spacing `a_c` of a bond of the layers by the factor.** -/
@[simp]
theorem ac_lbondEquiv (c : LBond S) : (h.lbondEquiv c).ac = S.dilationFactor S' * c.ac :=
  h.sp_eq c.1.1

/-- **The points of `𝐁` of a sequence and of its dilation**: `(j, y) ↦ (j, λ y)`. -/
def bptEquiv : BPt S ≃ BPt S' where
  toFun y := ⟨(y.1.1, S.dilation S' y.1.2), h.mem_detSet_iff.2 y.2⟩
  invFun y := ⟨(y.1.1, S'.dilation S y.1.2), h.mem_detSet_iff.1 (by
    rw [dilation_apply_dilation]
    exact y.2)⟩
  left_inv y := Subtype.ext <| Prod.ext rfl (dilation_apply_dilation _ _ _)
  right_inv y := Subtype.ext <| Prod.ext rfl (dilation_apply_dilation _ _ _)

@[simp]
theorem bptEquiv_val (y : BPt S) : (h.bptEquiv y).1 = (y.1.1, S.dilation S' y.1.2) :=
  rfl

@[simp]
theorem bptEquiv_symm_val (y : BPt S') :
    (h.bptEquiv.symm y).1 = (y.1.1, S'.dilation S y.1.2) :=
  rfl

/-- The inverse of the transport of the points of `𝐁` is the transport back. -/
@[simp]
theorem bptEquiv_symm : h.bptEquiv.symm = h.symm.bptEquiv :=
  Equiv.ext fun _ ↦ Subtype.ext rfl

/-- The transport back of a transported point of `𝐁` is the point. -/
@[simp]
theorem symm_bptEquiv_bptEquiv (y : BPt S) : h.symm.bptEquiv (h.bptEquiv y) = y := by
  rw [← h.bptEquiv_symm, Equiv.symm_apply_apply]

/-- **The dilation multiplies the spacing `a_y` of a point of `𝐁` by the factor.** -/
@[simp]
theorem ay_bptEquiv (y : BPt S) : (h.bptEquiv y).ay = S.dilationFactor S' * y.ay :=
  h.sp_eq y.1.1

/-- **The pairing `Σ_c a_c⁴ tr μ(c) ν(c)` of the transported functions on the bonds of the layers
is `λ⁴` times the pairing** (`λ` the factor of the dilation); with the scaling `λ⁴` of
`pairForm1`, it gives the covariance of the transposes `Q^*`. -/
theorem pairLB_comp_symm {N : ℕ} (f g : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    pairLB S' N (f ∘ h.lbondEquiv.symm) (g ∘ h.lbondEquiv.symm) =
      ((S.dilationFactor S' ^ 4 : ℝ) : ℂ) * pairLB S N f g :=
  CriticalConcrete.pairF_comp_symm _ h.ac_lbondEquiv f g

/-- **The pairing `Σ_y a_y⁴ tr μ(y) ν(y)` of the transported functions on `𝐁` is `λ⁴` times the
pairing** (`def:operators`(iii)). -/
theorem pairB_comp_symm {N : ℕ} (f g : BPt S → Matrix (Fin N) (Fin N) ℂ) :
    pairB S' N (f ∘ h.bptEquiv.symm) (g ∘ h.bptEquiv.symm) =
      ((S.dilationFactor S' ^ 4 : ℝ) : ℂ) * pairB S N f g :=
  CriticalConcrete.pairF_comp_symm _ h.ay_bptEquiv f g

/-! ### The lattices in their own units and the coordinates -/

/-- The two sequences have the same `h = (L - 1)/2`. -/
theorem hS_eq : hS S' = hS S := by
  simp only [hS, h.L_eq]

/-- **The lattices `T^{(j)}`, `j ≤ k, k'`, in their own units have the same sizes** on a sequence
and on its dilation: `2L^{m_𝕋 + k - j} = 2L^{m_𝕋' + k' - j}`. -/
theorem nn_eq {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k) :
    nn (hS S) S.mT S.k j = nn (hS S') S'.mT S'.k j := by
  have := h.mT_add_k
  rw [h.hS_eq, nn, nn]
  congr 2
  omega

/-- The fine lattices of a sequence and of its dilation have the same size. -/
theorem N0_eq : N0 S = N0 S' :=
  h.nn_eq (Nat.zero_le _) (Nat.zero_le _)

/-- **The dilation of the point `x a₀` of a fine site is the point `x a₀'` of the site
transported along `N0_eq`.** -/
theorem dilation_emb (x : Site (N0 S)) :
    S.dilation S' (emb (N := N0 S) S.L S.k S.mT x) =
      emb (N := N0 S') S'.L S'.k S'.mT (x.cast h.N0_eq) := by
  funext ν
  simp only [dilation, torDilate_apply, emb, AddCircle.equivAddCircle_apply_mk,
    Site.val_cast_apply, h.eta_eq, dilationFactor]
  congr 1
  ring

/-- **Upstream's coordinates commute with the dilation**: the site of `T'^{(j)}` of the dilation of
a point `y` of the fine lattice is the site of `T^{(j)}` of `y`, transported along `nn_eq`
(`j ≤ k, k'`). -/
theorem crd_dilation {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k) {y : Tor (ellT S.L S.mT)}
    (hy : y ∈ S.TL 0) : crd S' j (S.dilation S' y) = (crd S j y).cast (h.nn_eq hj hj') := by
  rw [SeqDom.TL, ← range_emb (N := N0 S) S.Lpos (SequenceAverages.N0_eq S)] at hy
  obtain ⟨x, rfl⟩ := hy
  have hinj := emb_injective (N := N0 S) (L := S.L) (k := S.k) (m := S.mT) S.Lpos
    (SequenceAverages.N0_eq S)
  have hinj' := emb_injective (N := N0 S') (L := S'.L) (k := S'.k) (m := S'.mT) S'.Lpos
    (SequenceAverages.N0_eq S')
  rw [h.dilation_emb]
  simp only [crd, Function.leftInverse_invFun hinj x, Function.leftInverse_invFun hinj' _,
    Site.val_cast_apply, h.L_eq]
  exact (Site.cast_natCast _ _).symm

/-- **The coordinates of a bond of the layers commute with the dilation**: the site of the first
end of the dilated bond, in the units of its scale, is the transported site. -/
theorem crd_lbondEquiv (c : LBond S) :
    crd S' (h.lbondEquiv c).scale (h.lbondEquiv c).1.2.1 =
      (crd S c.scale c.1.2.1).cast (h.nn_eq c.2.1 (h.lbondEquiv c).2.1) :=
  h.crd_dilation c.2.1 (h.lbondEquiv c).2.1 (S.TL_subset_TL_zero _ c.2.2.1)

/-- The coordinates of a point of `𝐁` commute with the dilation. -/
theorem crd_bptEquiv (y : BPt S) :
    crd S' (h.bptEquiv y).1.1 (h.bptEquiv y).1.2 =
      (crd S y.1.1 y.1.2).cast (h.nn_eq y.2.1 (h.bptEquiv y).2.1) :=
  h.crd_dilation y.2.1 (h.bptEquiv y).2.1 (S.TL_subset_TL_zero _ y.2.2.1.2)

/-! ### Truncation -/

omit h in
/-- **Truncating after an order commutes with the dilation** (upstream's `SeqDom.truncate`, the
sequences of the induction of `thm:landau-gauge` and the old sequence of a step). -/
protected theorem truncate (h : S.IsDilation S') (n : ℕ) :
    (S.truncate n).IsDilation (S'.truncate n) where
  L_eq := h.L_eq
  mT_add_k := h.mT_add_k
  mM_eq := h.mM_eq
  R_eq := h.R_eq
  Ω_eq j := by
    by_cases hj : j ≤ n
    · rw [truncate_Ω_of_le _ hj, truncate_Ω_of_le _ hj]
      exact h.Ω_eq j
    · rw [truncate_Ω_of_lt _ (Nat.lt_of_not_ge hj), truncate_Ω_of_lt _ (Nat.lt_of_not_ge hj),
        image_empty]

end IsDilation

end Lattices.SeqDom

end CoreLean
