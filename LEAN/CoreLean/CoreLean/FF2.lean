module

public import CoreLean.FF1
public import CoreLean.WalkFirstFactor
public import CoreLean.WalkUnitsL2SW2

@[expose] public section

/-! # The field norm of a factor of one cube on `1`-forms

BALABAN_CORE.tex, l. 9822–9826 and 9984 (the family `𝓕_□` of `lem:g-walks`): the argument of `first_factor_fieldNorm`
for a linear map `T` of `1`-forms. The source is the sum of its restrictions to the blocks (`blockPiece1`); for each
piece the values of `T` decay as `cv a_y²e^{-ρd(y,z)}`, the differences `D_1(TJ)_i` as `cg a_w e^{-(ρ/2)d(w,z)}`, and the
Hölder norms of the cut-off pieces `ζ_pD_1(TJ)_i` as `ch a_p e^{-rd(p,z)}`; with the transports of `V` in `Δ̃(y)`,
`fieldNorm4_le` gives `N_y(TJ) ≤ a₀^{-1}Ka_yΣ_ze^{-rd(y,z)}[J]_z`, `[J]_z = Σ_i[J_i]_z`.
* `blockPiece1`, `sum_blockPiece1`, `first_factor_fieldNorm4`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds Transports SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- The restriction of a `1`-form to the block `Δ(z)`. -/
noncomputable def blockPiece1 (J : Forms) (z : Bp S) : Forms := fun i => blockPiece (J i) z

lemma sum_blockPiece1 (J : Forms) : ∑ z : Bp S, blockPiece1 J z = J := by
  funext i
  rw [Finset.sum_apply]
  exact sum_blockPiece (J i)

/-- The block norm of a `1`-form used here: the sum over the components. -/
noncomputable def nrm4 (J : Forms) (z : Bp S) : ℝ := ∑ i, nrmB S (J i) z

lemma nrm4_nonneg (J : Forms) (z : Bp S) : 0 ≤ nrm4 J z := Finset.sum_nonneg fun _ _ => nrmB_nonneg _ _

lemma norm_blockPiece1_le (J : Forms) (z : Bp S) (i : Fin 4) (x : Fine) : ‖blockPiece1 J z i x‖ ≤ nrm4 J z :=
  (norm_blockPiece_le (J i) z x).trans
    (Finset.single_le_sum (f := fun k => nrmB S (J k) z) (fun _ _ => nrmB_nonneg _ _) (Finset.mem_univ i))

lemma norm_pi_sum_le {ι : Type*} (s : Finset ι) (g : ι → Fin 4 → Mat) :
    ‖fun i => ∑ z ∈ s, g z i‖ ≤ ∑ z ∈ s, ‖g z‖ := by
  have e : (fun i => ∑ z ∈ s, g z i) = ∑ z ∈ s, g z := by funext i; rw [Finset.sum_apply]
  rw [e]
  exact norm_sum_le _ _

open Classical in
/-- **The field norm of a map of `1`-forms** (core l. 9822–9826, for `1`-forms) from its bounds on the sources of one
block. -/
theorem first_factor_fieldNorm4 (hLT : 10 < S.L ^ S.mT) (hRM : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (V : Config N (SequenceAverages.N0 S)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (T : Forms →ₗ[ℂ] Forms) {cv cg ch ρ r : ℝ} (hcv : 0 ≤ cv) (hcg : 0 ≤ cg) (hch : 0 ≤ ch)
    (hr : 0 ≤ r) (hrρ : r ≤ ρ / 2)
    (hval : ∀ (J : Forms) (z : Bp S), (∀ i x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → J i x = 0) →
      ∀ A : ℝ, 0 ≤ A → (∀ i x, ‖J i x‖ ≤ A) → ∀ (y : Bp S) x, x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 →
        ‖fun i => T J i x‖ ≤ cv * aB S y ^ 2 * Real.exp (-(ρ * S.dF y.1 z.1)) * A)
    (hgrad : ∀ (i μ : Fin 4) (J : Forms) (w z : Bp S),
      (∀ i x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → J i x = 0) → ∀ A : ℝ, 0 ≤ A → (∀ i x, ‖J i x‖ ≤ A) →
      ∀ x, x ∈ Blk S.toDomSeq (S.toDomSeq.sc w.1) w.1 →
        ‖Dd true V μ (T J i) x‖ ≤ cg * aB S w * Real.exp (-(ρ / 2 * S.dF w.1 z.1)) * A)
    (hhold : ∀ (i μ : Fin 4) (J : Forms) (p z : Bp S),
      (∀ i x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → J i x = 0) → ∀ A : ℝ, 0 ≤ A → (∀ i x, ‖J i x‖ ≤ A) →
      holderNorm S.L (S.toDomSeq.sc p.1) V β
        (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • Dd true V μ (T J i) x) ≤
        ch * aB S p * Real.exp (-(r * S.dF p.1 z.1)) * A)
    (y : Bp S) (hVT : VectorBlockTransports S V y 2) (J : Forms) :
    retainedBlockNorm V β (.field 4) (T J) y ≤
      (SequenceAverages.a0 S)⁻¹ * ((cv + cg * (S.L : ℝ) ^ 2 * Real.exp (4 * ρ * (S.L : ℝ) ^ 3) +
        96 * (S.L : ℝ) ^ 2 * (4 * ch * (S.L : ℝ) ^ 2 * Real.exp (8 * r * (S.L : ℝ) ^ 3) +
          257 * (cg * (S.L : ℝ) ^ 2 * Real.exp (4 * ρ * (S.L : ℝ) ^ 3)))) *
        aB S y * ∑ z : Bp S, Real.exp (-(r * S.dF y.1 z.1)) * nrm4 J z) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith
  have hρ : 0 ≤ ρ := by linarith
  set Sr := ∑ z : Bp S, Real.exp (-(r * S.dF y.1 z.1)) * nrm4 J z with hSr
  have hS0 : 0 ≤ Sr := Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrm4_nonneg _ _)
  have haBy := aB_pos S y
  set E1 := Real.exp (4 * ρ * (S.L : ℝ) ^ 3)
  set E2 := Real.exp (8 * r * (S.L : ℝ) ^ 3)
  have hE1 : 0 ≤ E1 := (Real.exp_pos _).le
  have hE2 : 0 ≤ E2 := (Real.exp_pos _).le
  have hscale : ∀ (z0 : Fine) (p : Bp S), Blocks.dinf z0 y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf z0 p.1 < S.L ^ S.toDomSeq.sc p.1 → aB S p ≤ (S.L : ℝ) ^ 2 * aB S y := by
    intro z0 p h1 h2
    have := (near_points hRM h1 h2).2.2
    simp only [aB]; rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  -- the decomposition of the source
  have hdec : T J = ∑ z : Bp S, T (blockPiece1 J z) := by
    conv_lhs => rw [← sum_blockPiece1 J]
    exact map_sum T _ _
  have hcomp : ∀ i, T J i = ∑ z : Bp S, T (blockPiece1 J z) i := fun i => by
    rw [hdec, Finset.sum_apply]
  have hDdec : ∀ i μ, Dd true V μ (T J i) = ∑ z : Bp S, Dd true V μ (T (blockPiece1 J z) i) := by
    intro i μ
    rw [hcomp i]
    exact map_sum (DdL true V μ) _ _
  have hsupp : ∀ z i x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → blockPiece1 J z i x = 0 :=
    fun z i x hx => blockPiece_of_not_mem (J i) z hx
  -- the bounds `A₀`, `A₁`, `A₂`
  have hA0 : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, ‖fun i => T J i x‖ ≤ cv * aB S y ^ 2 * Sr := by
    intro x hx
    have e : (fun i => T J i x) = fun i => ∑ z : Bp S, T (blockPiece1 J z) i x := by
      funext i; rw [hcomp i, Finset.sum_apply]
    rw [e]
    refine (norm_pi_sum_le Finset.univ (fun z i => T (blockPiece1 J z) i x)).trans ?_
    rw [hSr, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    refine (hval (blockPiece1 J z) z (hsupp z) (nrm4 J z) (nrm4_nonneg _ _)
      (norm_blockPiece1_le J z) y x hx).trans ?_
    have hrz : Real.exp (-(ρ * S.dF y.1 z.1)) ≤ Real.exp (-(r * S.dF y.1 z.1)) :=
      Real.exp_le_exp.2 (by nlinarith [S.dF_nonneg y.1 z.1])
    have hn := nrm4_nonneg J z
    calc cv * aB S y ^ 2 * Real.exp (-(ρ * S.dF y.1 z.1)) * nrm4 J z ≤
          cv * aB S y ^ 2 * Real.exp (-(r * S.dF y.1 z.1)) * nrm4 J z := by gcongr
      _ = _ := by ring
  have hA1 : ∀ i μ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      ‖Dfw 1 V μ (T J i) x‖ ≤ cg * (S.L : ℝ) ^ 2 * E1 * aB S y * Sr := by
    intro i μ x hx
    let w : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hxw : x ∈ Blk S.toDomSeq (S.toDomSeq.sc w.1) w.1 := mem_blk_bc S x
    have hxw' : Blocks.dinf x w.1 < S.L ^ S.toDomSeq.sc w.1 := by exact_mod_cast SFBounds.dinf_lt_of_blk S hxw
    have hw := hscale x w hx hxw'
    change ‖Dd true V μ (T J i) x‖ ≤ _
    rw [hDdec, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    rw [hSr, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    refine (hgrad i μ (blockPiece1 J z) w z (hsupp z) (nrm4 J z) (nrm4_nonneg _ _) (norm_blockPiece1_le J z)
      x hxw).trans ?_
    have hsh := exp_shift (S := S) (ρ / 2) (by linarith) y.1 w.1 z.1
    obtain ⟨hdyw, -, -⟩ := near_points hRM hx hxw'
    have hE : Real.exp (ρ / 2 * S.dF y.1 w.1) ≤ E1 :=
      Real.exp_le_exp.2 (by nlinarith [S.dF_nonneg y.1 w.1])
    have hrz : Real.exp (-(ρ / 2 * S.dF y.1 z.1)) ≤ Real.exp (-(r * S.dF y.1 z.1)) :=
      Real.exp_le_exp.2 (by nlinarith [S.dF_nonneg y.1 z.1])
    have hexp : Real.exp (-(ρ / 2 * S.dF w.1 z.1)) ≤ E1 * Real.exp (-(r * S.dF y.1 z.1)) :=
      hsh.trans (mul_le_mul hE hrz (Real.exp_pos _).le hE1)
    have hn := nrm4_nonneg J z
    calc cg * aB S w * Real.exp (-(ρ / 2 * S.dF w.1 z.1)) * nrm4 J z ≤
          cg * ((S.L : ℝ) ^ 2 * aB S y) * (E1 * Real.exp (-(r * S.dF y.1 z.1))) * nrm4 J z := by
          gcongr
      _ = _ := by ring
  have hA2 : ∀ (i : Fin 4) (p : Bp S), (∃ z, Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 ∧
      Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1) → holderNorm S.L (S.toDomSeq.sc p.1) V β
        (fun μ x => ((determiningCutoff p x : ℝ) : ℂ) • Dfw 1 V μ (T J i) x) ≤
        4 * ch * (S.L : ℝ) ^ 2 * E2 * aB S y * Sr := by
    rintro i p ⟨z0, hz0y, hz0p⟩
    obtain ⟨hdyp, -, -⟩ := near_points hRM hz0y hz0p
    refine (holderNorm_fin4_le _).trans ?_
    have hμ : ∀ μ : Fin 4, holderNorm S.L (S.toDomSeq.sc p.1) V β
        (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • Dfw 1 V μ (T J i) x) ≤
        ch * (S.L : ℝ) ^ 2 * E2 * aB S y * Sr := by
      intro μ
      have e : (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • Dfw 1 V μ (T J i) x) =
          fun (_ : Unit) x => ∑ z : Bp S,
            ((determiningCutoff p x : ℝ) : ℂ) • Dd true V μ (T (blockPiece1 J z) i) x := by
        funext _ x
        change _ • Dd true V μ (T J i) x = _
        rw [hDdec, Finset.sum_apply, Finset.smul_sum]
      rw [e]
      refine (SFBounds.holderNorm_sum_le S Finset.univ _).trans ?_
      rw [hSr, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      refine (hhold i μ (blockPiece1 J z) p z (hsupp z) (nrm4 J z) (nrm4_nonneg _ _)
        (norm_blockPiece1_le J z)).trans ?_
      have hsh := exp_shift (S := S) r hr y.1 p.1 z.1
      have hE : Real.exp (r * S.dF y.1 p.1) ≤ E2 := Real.exp_le_exp.2 (by nlinarith [S.dF_nonneg y.1 p.1])
      have hexp : Real.exp (-(r * S.dF p.1 z.1)) ≤ E2 * Real.exp (-(r * S.dF y.1 z.1)) :=
        hsh.trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le)
      have hp := hscale z0 p hz0y hz0p
      have hn := nrm4_nonneg J z
      calc ch * aB S p * Real.exp (-(r * S.dF p.1 z.1)) * nrm4 J z ≤
            ch * ((S.L : ℝ) ^ 2 * aB S y) * (E2 * Real.exp (-(r * S.dF y.1 z.1))) * nrm4 J z := by
            gcongr
        _ = _ := by ring
    calc ∑ μ : Fin 4, holderNorm S.L (S.toDomSeq.sc p.1) V β
          (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • Dfw 1 V μ (T J i) x) ≤
          ∑ _μ : Fin 4, ch * (S.L : ℝ) ^ 2 * E2 * aB S y * Sr := Finset.sum_le_sum fun μ _ => hμ μ
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hT := ball_transport hLT y hVT
  have h := fieldNorm4_le hRM8 V hβ0 hβ1 y (T J) (A₀ := cv * aB S y ^ 2 * Sr)
    (A₁ := cg * (S.L : ℝ) ^ 2 * E1 * aB S y * Sr) (A₂ := 4 * ch * (S.L : ℝ) ^ 2 * E2 * aB S y * Sr)
    (Γ := 2 ^ 8) (by positivity) (by positivity) (by positivity) (by positivity) hA0 hA1 hA2 hT
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

end CoreLean.WalkLocal
