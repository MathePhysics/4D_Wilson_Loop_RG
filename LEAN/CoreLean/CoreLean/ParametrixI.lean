module

public import CoreLean.ParametrixTerms
public import CoreLean.WalkProductII

@[expose] public section

/-! # `lem:parametrix-walks`(i): the family `(Θ_κ)` of the errors of the parametrix

BALABAN_CORE.tex, l. 9860, 9868–9872. An error term `X` (`-[𝒜_ι, h̄_□]` or `-h̄_□1_{S_□}𝒜_ι1_{S_□}`) whose entries vanish
where those of `𝒜_ι` do and are at most `βa_{c₋}^qe^{-δ'd_ω(c₋, c'₋)}`, `δ' ≥ θ`, has the block bound of (W1) with the
walk `ω(ι)`, the number `8β`, the exponent `q`, and the rate `θ` (`errTerm_bound`); its product with `Γ_□h̄_□` follows by
`WalkProduct.product_bound`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity
  BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

open Classical in
/-- **The parts of (W1) give the abstract bound** at the walk (the converse of `bound_of_Bound`). -/
lemma Bound_of_parts {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {n₁ : E₁ → Bp S → ℝ} {n₂ : E₂ → Bp S → ℝ} {T : E₁ → E₂} {ω : RWalk hD RW} {b : ℝ}
    {p : ℤ} {δ : ℝ}
    (hvan : ∀ f (y : Bp S), y.1 ∉ enl ω.first.1 (ω.first.2 + 4) → n₂ (T f) y = 0)
    (hbd : ∀ f (y : Bp S), y.1 ∈ enl ω.first.1 (ω.first.2 + 4) →
      n₂ (T f) y ≤ b * vectorBlockSpacing S y.1 ^ p *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl ω.last.1 (ω.last.2 + 4)),
          Real.exp (-(δ * ω.dist y.1 y'.1)) * n₁ f y') :
    WalkProduct.Bound (retainedCompositionSetting S) (walksB hD) n₁ n₂ T ω.toCL b p δ 0 := by
  intro f
  refine ⟨fun y hy => hvan f y fun h' => hy ((mem_first_toCL _ y).2 h'), fun y hy => ?_⟩
  refine (hbd f y ((mem_first_toCL _ y).1 hy)).trans (le_of_eq ?_)
  simp only [zero_mul, add_zero]
  congr 1
  refine Finset.sum_congr ?_ fun y' _ => ?_
  · ext y'; rw [mem_last_toCL]; simp
  · rw [RWalk.dist_toCL]; rfl

open Classical in
/-- **(W1) of an error term from its entries**, at the rate `θ ≤ δ'`, with the number `8β`. -/
lemma errTerm_bound (hRM : S.L ≤ S.R * S.L ^ S.mM) (ω : RWalk hD RW) (U : Config N (SequenceAverages.N0 S))
    (X Aop : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) {β θ δ' : ℝ} {q : ℤ} (hβ : 0 ≤ β) (hθ : θ ≤ δ')
    (hXA : ∀ c c' Z, entry Aop c c' Z = 0 → entry X c c' Z = 0)
    (hin : ∀ c c' Z, initialFine S c' ∉ enl ω.last.1 (ω.last.2 + 4) → entry Aop c c' Z = 0)
    (hout : ∀ c c' Z, initialFine S c ∉ enl ω.first.1 (ω.first.2 + 4) → entry Aop c c' Z = 0)
    (hent : ∀ c c' Z, ‖entry X c c' Z‖ ≤ β * vectorBlockSpacing S (initialFine S c) ^ q *
      Real.exp (-(δ' * ω.dist (initialFine S c) (initialFine S c'))) * ‖Z‖) :
    WalkProduct.Bound (retainedCompositionSetting S) (walksB hD) ((dataKind (N := N) S).blk U)
      ((dataKind (N := N) S).blk U) X ω.toCL (8 * β) q θ 0 := by
  have hent' : ∀ c c' Z, ‖entry X c c' Z‖ ≤ β * vectorBlockSpacing S (initialFine S c) ^ q *
      Real.exp (-(θ * ω.dist (initialFine S c) (initialFine S c'))) * ‖Z‖ := fun c c' Z => by
    refine (hent c c' Z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hβ (zpow_nonneg (vectorBlockSpacing_pos S _).le _))) (norm_nonneg _))
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hθ (ω.dist_nonneg _ _)))
  refine Bound_of_parts (fun f y hy => blk_eq_zero_of_entries hRM U X _
    (fun c c' Z hc => hXA c c' Z (hout c c' Z hc)) f y hy) (fun f y _ => ?_)
  exact blk_le_of_entries hRM U X _ ω.dist hβ (fun c c' Z hc' => hXA c c' Z (hin c c' Z hc')) hent' f y

lemma first_of_single (ω : RWalk hD RW) {a : Cube S hM hR × ℕ} (h : ω.cubes = [a]) : ω.first = a := by
  have key : ∀ (l : List (Cube S hM hR × ℕ)) (hl : l ≠ []), l = [a] → l.head hl = a := by
    intro l hl e
    subst e
    rfl
  exact key ω.cubes ω.ne h

lemma last_of_single (ω : RWalk hD RW) {a : Cube S hM hR × ℕ} (h : ω.cubes = [a]) : ω.last = a := by
  have key : ∀ (l : List (Cube S hM hR × ℕ)) (hl : l ≠ []), l = [a] → l.getLast hl = a := by
    intro l hl e
    subst e
    rfl
  exact key ω.cubes ω.ne h

/-! ### The gauge action on the data -/

lemma hMul_act (h : LBond S → ℝ) (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : LBond S → Mat) :
    hMul h ((dataKind (N := N) S).act u f) = (dataKind (N := N) S).act u (hMul h f) := by
  funext c
  simp only [hMul_apply, dataKind, Ad, Matrix.mul_smul, Matrix.smul_mul]

open Classical in
lemma restr_act (T : Set (LBond S)) (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : LBond S → Mat) :
    restrBonds T ((dataKind (N := N) S).act u f) = (dataKind (N := N) S).act u (restrBonds T f) := by
  funext c
  simp only [restrBonds, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply, dataKind]
  split_ifs <;> simp [Ad]

lemma act_sub (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f g : LBond S → Mat) :
    (dataKind (N := N) S).act u (f - g) = (dataKind (N := N) S).act u f - (dataKind (N := N) S).act u g := by
  funext c
  simp only [dataKind, Pi.sub_apply, Ad, mul_sub, sub_mul]

lemma act_neg (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : LBond S → Mat) :
    (dataKind (N := N) S).act u (-f) = -(dataKind (N := N) S).act u f := by
  funext c
  simp only [dataKind, Pi.neg_apply, Ad, mul_neg, neg_mul]

/-! ### The error terms -/

/-- **The error operator**: `-h̄1_T𝒜1_T` (kind `true`) or `-[𝒜, h̄] = -(𝒜h̄ - h̄𝒜)` (kind `false`). -/
def errOp (Aop : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (h : LBond S → ℝ) (T : Set (LBond S)) (kind : Bool) :
    (LBond S → Mat) →L[ℂ] (LBond S → Mat) :=
  if kind then -((hMul h).comp ((restrBonds T).comp (Aop.comp (restrBonds T))))
  else -(Aop.comp (hMul h) - (hMul h).comp Aop)

/-- The terms `Θ_κ` of the statement are the error operators followed by `Γ_□h̄_□`. -/
lemma theta_eq (Aop Y : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (h : LBond S → ℝ) (T : Set (LBond S))
    (kind : Bool) :
    (if kind then -((hMul h).comp ((restrBonds T).comp (Aop.comp ((restrBonds T).comp Y))))
      else -((Aop.comp (hMul h) - (hMul h).comp Aop).comp Y)) = (errOp Aop h T kind).comp Y := by
  cases kind
  · simp only [errOp, Bool.false_eq_true, if_false, ContinuousLinearMap.neg_comp]
  · simp only [errOp, if_true, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc]

/-- The entries of the error operator vanish where those of `𝒜` do. -/
lemma errOp_entry_zero (Aop : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (h : LBond S → ℝ) (T : Set (LBond S))
    (kind : Bool) (c c' : LBond S) (Z : Mat) (h0 : entry Aop c c' Z = 0) : entry (errOp Aop h T kind) c c' Z = 0 := by
  have hneg : ∀ K : (LBond S → Mat) →L[ℂ] (LBond S → Mat), entry (-K) c c' Z = -entry K c c' Z := fun K => rfl
  cases kind
  · simp only [errOp, Bool.false_eq_true, if_false, hneg, entry_comm, h0, smul_zero, neg_zero]
  · classical
    simp only [errOp, if_true, hneg, entry_hMul_comp, entry_restr, h0]
    split_ifs <;> simp

/-- **The entries of the error operators**: `(C_hL/(δM_w))b a^q e^{-δd_ω/2}` for the commutator, `τb a^q e^{-δd_ω/2}`
for `h̄1_T𝒜1_T`, given the entry bounds of `𝒜` and of `1_T𝒜1_T`. -/
lemma errOp_entry_le (Aop : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (h : LBond S → ℝ) (T : Set (LBond S))
    (kind : Bool) {Ch b δ τ : ℝ} {q : ℤ} (hCh : 0 ≤ Ch) (hb : 0 ≤ b) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (dω : Fine → Fine → ℝ) (hdω : ∀ x x', S.dF x x' ≤ dω x x') (hh : ∀ c, 0 ≤ h c ∧ h c ≤ 1)
    (hLip : ∀ c c', |h c - h c'| ≤ Ch * S.L * S.dF (initialFine S c) (initialFine S c') / (S.L : ℝ) ^ S.mM)
    (hent : ∀ c c' Z, ‖entry Aop c c' Z‖ ≤ b * vectorBlockSpacing S (initialFine S c) ^ q *
      Real.exp (-(δ * dω (initialFine S c) (initialFine S c'))) * ‖Z‖)
    (hEent : kind = true → ∀ c c' Z, ‖entry ((restrBonds T).comp (Aop.comp (restrBonds T))) c c' Z‖ ≤
      τ * b * vectorBlockSpacing S (initialFine S c) ^ q *
        Real.exp (-(δ / 2 * dω (initialFine S c) (initialFine S c'))) * ‖Z‖)
    (c c' : LBond S) (Z : Mat) :
    ‖entry (errOp Aop h T kind) c c' Z‖ ≤ (if kind then τ * b else Ch * S.L / (δ * (S.L : ℝ) ^ S.mM) * b) *
      vectorBlockSpacing S (initialFine S c) ^ q *
        Real.exp (-(δ / 2 * dω (initialFine S c) (initialFine S c'))) * ‖Z‖ := by
  have hneg : ∀ K : (LBond S → Mat) →L[ℂ] (LBond S → Mat), entry (-K) c c' Z = -entry K c c' Z := fun K => rfl
  cases kind
  · simp only [errOp, Bool.false_eq_true, if_false, hneg, norm_neg]
    exact comm_entry_le Aop h hCh hb hδ dω hdω hLip hent c c' Z
  · simp only [errOp, if_true, hneg, norm_neg, entry_hMul_comp, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |h c| ≤ 1 := by rw [abs_of_nonneg (hh c).1]; exact (hh c).2
    calc |h c| * ‖entry ((restrBonds T).comp (Aop.comp (restrBonds T))) c c' Z‖
        ≤ 1 * (τ * b * vectorBlockSpacing S (initialFine S c) ^ q *
            Real.exp (-(δ / 2 * dω (initialFine S c) (initialFine S c'))) * ‖Z‖) :=
          mul_le_mul h1 (hEent rfl c c' Z) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- `v ↦ F(v)G(v)` is holomorphic where `F` and `G` are. -/
lemma analyticAt_comp_clm {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
    [NormedSpace ℂ V] {F G : V → E →L[ℂ] E} {v : V} (hF : AnalyticAt ℂ F v) (hG : AnalyticAt ℂ G v) :
    AnalyticAt ℂ (fun v => (F v).comp (G v)) v :=
  ((ContinuousLinearMap.compL ℂ E E E).analyticAt_bilinear _).comp (hF.prod hG)

/-- The indices `(ι, □, kind)` of (i): `□̃^{r_*+4}` meets the last enlarged cube of `ω(ι)`, and `ι ∉ I_□` for the kind
`true`. -/
abbrev ErrIdx {I : Type} (ω : I → RWalk hD RW) (Isq : Cube S hM hR → Set I) (rs : ℕ) :=
  {k : I × {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} × Bool //
    (enl k.2.1.1 (rs + 4) ∩ enl (ω k.1).last.1 ((ω k.1).last.2 + 4)).Nonempty ∧ (k.2.2 = true → k.1 ∉ Isq k.2.1.1)}

section FamilyI

variable {G : GaugeGroup N}

open Classical in
/-- The junction of the walk of `A_ι` and the walk `(□, r_s)` of an index of the error terms. -/
lemma errJun {I : Type} (ω : I → RWalk hD RW) (Isq : Cube S hM hR → Set I) (rs : ℕ)
    (ω₁ : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} → RWalk hD RW)
    (hω₁ : ∀ sq, (ω₁ sq).cubes = [(sq.1, rs)]) (k : ErrIdx ω Isq rs) :
    (enl (ω k.1.1).last.1 ((ω k.1.1).last.2 + 4) ∩ enl (ω₁ k.1.2.1).first.1 ((ω₁ k.1.2.1).first.2 + 4)).Nonempty := by
  rw [first_of_single _ (hω₁ k.1.2.1), Set.inter_comm]
  exact k.2.1

/-- **The walks of the error terms** of `lem:parametrix-walks`(i): the walk of `A_ι` followed by `(□, r_s)`. -/
def errW {I : Type} (ω : I → RWalk hD RW) (Isq : Cube S hM hR → Set I) (rs : ℕ)
    (ω₁ : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} → RWalk hD RW)
    (hω₁ : ∀ sq, (ω₁ sq).cubes = [(sq.1, rs)]) (k : ErrIdx ω Isq rs) : RWalk hD RW :=
  (ω k.1.1).append (ω₁ k.1.2.1) (errJun ω Isq rs ω₁ hω₁ k)

lemma errW_cubes {I : Type} (ω : I → RWalk hD RW) (Isq : Cube S hM hR → Set I) (rs : ℕ)
    (ω₁ : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} → RWalk hD RW)
    (hω₁ : ∀ sq, (ω₁ sq).cubes = [(sq.1, rs)]) (k : ErrIdx ω Isq rs) :
    (errW ω Isq rs ω₁ hω₁ k).cubes = (ω k.1.1).cubes ++ [(k.1.2.1.1, rs)] := by
  show (ω k.1.1).cubes ++ (ω₁ k.1.2.1).cubes = _
  rw [hω₁]

/-- **`lem:parametrix-walks`(i)**, with the terms written as `X_κ(Γ_□h̄_□)` (`errOp`, `theta_eq`). -/
theorem parametrix_i_core (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (q : ℤ) (δ θ A CΓ τ Ch : ℝ) (rs : ℕ)
    (hδ : 0 < δ) (hθ : 0 < θ) (hθδ : θ ≤ δ / 2) (hτ : 0 ≤ τ) (hCh : 1 ≤ Ch) (hrs : rs ≤ RW)
    {I : Type} (ω : I → RWalk hD RW) (b : I → ℝ) (Aι : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hA : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 A q δ ω b Aι)
    (hent : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c c' Z,
      ‖entry (Aι ι Φ) c c' Z‖ ≤ b ι * vectorBlockSpacing S (initialFine S c) ^ q *
        Real.exp (-(δ * (ω ι).dist (initialFine S c) (initialFine S c'))) * ‖Z‖)
    (Ssq : Cube S hM hR → Set (LBond S)) (Isq : Cube S hM hR → Set I) (hbar : Cube S hM hR → LBond S → ℝ)
    (hbar01 : ∀ sq c, 0 ≤ hbar sq c ∧ hbar sq c ≤ 1)
    (hLip : ∀ sq c c', |hbar sq c - hbar sq c'| ≤
      Ch * S.L * S.dF (initialFine S c) (initialFine S c') / (S.L : ℝ) ^ S.mM)
    (hEent : ∀ sq ι, ι ∉ Isq sq → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c c' Z,
      ‖entry ((restrBonds (Ssq sq)).comp ((Aι ι Φ).comp (restrBonds (Ssq sq)))) c c' Z‖ ≤
        τ * b ι * vectorBlockSpacing S (initialFine S c) ^ q *
          Real.exp (-(δ / 2 * (ω ι).dist (initialFine S c) (initialFine S c'))) * ‖Z‖)
    (ω₁ : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} → RWalk hD RW)
    (hω₁ : ∀ sq, (ω₁ sq).cubes = [(sq.1, rs)])
    (b₂ : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} → ℝ)
    (hr1 : (S.toContSeq).r1 (1 / 4) θ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hp : 4 * |(q : ℝ)| * Real.log S.L ≤ θ * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    ∃ bΘ : ErrIdx ω Isq rs → ℝ, ∀ Γ : Cube S hM hR → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat),
        IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CΓ (-q) θ ω₁ b₂
          (fun sq Φ => (Γ sq.1 Φ).comp (hMul (hbar sq.1))) →
        IsWalkFamily G (dataKind S) (dataKind S) 𝔔
          (8 * (S.toContSeq).c1 (1 / 4) θ * (S.L : ℝ) ^ q.natAbs * countN2 S.L RW * CΓ * A * Ch * S.L *
            ((δ * (S.L : ℝ) ^ S.mM)⁻¹ + τ)) 0 (θ / 2) (errW ω Isq rs ω₁ hω₁) bΘ
          (fun k Φ => (errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1) k.1.2.2).comp
            ((Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1)))) := by
  have hRM := L_le_RM (S := S) hR
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLm : 0 < (S.L : ℝ) ^ S.mM := pow_pos (by linarith) _
  have hfirst₁ : ∀ sq, (ω₁ sq).first = (sq.1, rs) := fun sq => first_of_single _ (hω₁ sq)
  have hjun : ∀ k : ErrIdx ω Isq rs, (enl (ω k.1.1).last.1 ((ω k.1.1).last.2 + 4) ∩
      enl (ω₁ k.1.2.1).first.1 ((ω₁ k.1.2.1).first.2 + 4)).Nonempty := fun k => by
    rw [hfirst₁, Set.inter_comm]
    exact k.2.1
  set ωΘ := errW ω Isq rs ω₁ hω₁ with hωΘdef
  have hωΘ : ∀ k, ωΘ k = (ω k.1.1).append (ω₁ k.1.2.1) (hjun k) := fun _ => rfl
  -- the numbers
  obtain ⟨β, hβ⟩ : ∃ β : ErrIdx ω Isq rs → ℝ, ∀ k, β k =
      if k.1.2.2 then τ * b k.1.1 else Ch * S.L / (δ * (S.L : ℝ) ^ S.mM) * b k.1.1 := ⟨_, fun _ => rfl⟩
  have hβ0 : ∀ k, 0 ≤ β k := fun k => by
    rw [hβ]
    split_ifs
    · exact mul_nonneg hτ (hA.b_nonneg _)
    · exact mul_nonneg (by positivity) (hA.b_nonneg _)
  have hc0 : 0 ≤ (S.toContSeq).c1 (1 / 4) θ * (S.L : ℝ) ^ q.natAbs := mul_nonneg (c1_nonneg _ _) (by positivity)
  -- admissibility on the two walks
  have hadm1 : ∀ k Φ, Admissible hD RW 𝔔 (ωΘ k).X Φ → Admissible hD RW 𝔔 (ω k.1.1).X Φ := fun k Φ h =>
    h.mono (by rw [hωΘ, RWalk.append_X]; exact Set.subset_union_left)
  have hadm2 : ∀ k Φ, Admissible hD RW 𝔔 (ωΘ k).X Φ → Admissible hD RW 𝔔 (ω₁ k.1.2.1).X Φ := fun k Φ h =>
    h.mono (by rw [hωΘ, RWalk.append_X]; exact Set.subset_union_right)
  -- the walks and the numbers do not depend on `Γ`
  refine ⟨fun k => (S.toContSeq).c1 (1 / 4) θ * (S.L : ℝ) ^ q.natAbs * (8 * β k) * b₂ k.1.2.1, fun Γ hF2 => ?_⟩
  -- (W1): the bound of the products
  have hprod : ∀ k Φ, Admissible hD RW 𝔔 (ωΘ k).X Φ →
      WalkProduct.Bound (retainedCompositionSetting S) (walksB hD) ((dataKind (N := N) S).blk Φ.U)
        ((dataKind (N := N) S).blk Φ.U)
        ((errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1) k.1.2.2).comp
          ((Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1))))
        (ωΘ k).toCL ((S.toContSeq).c1 (1 / 4) θ * (S.L : ℝ) ^ q.natAbs * (8 * β k) * b₂ k.1.2.1) 0 (θ / 2) 0 := by
    intro k Φ hΦ
    have ha1 := hadm1 k Φ hΦ
    have hentX : ∀ c c' Z, ‖entry (errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1) k.1.2.2) c c' Z‖ ≤
        β k * vectorBlockSpacing S (initialFine S c) ^ q *
          Real.exp (-(δ / 2 * (ω k.1.1).dist (initialFine S c) (initialFine S c'))) * ‖Z‖ := fun c c' Z => by
      rw [hβ]
      exact errOp_entry_le _ _ _ _ (by linarith) (hA.b_nonneg _) hδ hτ _ (dF_le_dist (ω k.1.1))
        (hbar01 k.1.2.1.1) (hLip k.1.2.1.1) (hent k.1.1 Φ ha1)
        (fun hk => hEent k.1.2.1.1 k.1.1 (k.2.2 hk) Φ ha1) c c' Z
    have h1 := errTerm_bound hRM (ω k.1.1) Φ.U (errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1) k.1.2.2)
      (Aι k.1.1 Φ) (hβ0 k) hθδ (fun c c' Z h0 => errOp_entry_zero _ _ _ _ c c' Z h0)
      (fun c c' Z hc' => entry_eq_zero_of_reads _ _ (hA.reads_last k.1.1 Φ ha1) c c' hc' Z)
      (fun c c' Z hc => entry_eq_zero_of_out hRM Φ.U _ _ (fun f y hy => hA.vanishes_first k.1.1 Φ ha1 f y hy)
        c c' hc Z) hentX
    have h2 := hF2.toBound (hadm2 k Φ hΦ)
    have hp' : 4 * |((-q : ℤ) : ℝ)| * Real.log S.L ≤ θ * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      rw [Int.cast_neg, abs_neg]
      exact hp
    have hB := WalkProduct.product_bound (B := retainedCompositionSetting S) (W := walksB hD)
      (n₁ := (dataKind (N := N) S).blk Φ.U) (n₂ := (dataKind (N := N) S).blk Φ.U)
      (n₃ := (dataKind (N := N) S).blk Φ.U) (dataKind_blk_nonneg S Φ.U) (dataKind_blk_nonneg S Φ.U)
      (fun l y y' => l.dF_le y.1 y'.1) hθ (sum_exp_dB_le hθ hr1) (mul_nonneg (by norm_num) (hβ0 k))
      (hF2.b_nonneg _) hp' h1 h2
    rw [hωΘ, toCL_append]
    have e1 : (retainedCompositionSetting S).L ^ |((-q : ℤ) : ℝ)| = (S.L : ℝ) ^ q.natAbs := by
      show (S.L : ℝ) ^ |((-q : ℤ) : ℝ)| = _
      rw [natAbs_rpow, Int.natAbs_neg]
    rw [e1, add_neg_cancel] at hB
    exact hB
  refine ⟨fun k => mul_nonneg (mul_nonneg hc0 (mul_nonneg (by norm_num) (hβ0 k))) (hF2.b_nonneg _),
    fun k Φ hΦ f => ?_, fun k Φ hΦ f y hy => ?_, fun k Φ hΦ f y hy => ?_, fun k Φ Φ' hEq => ?_,
    fun k U v _ _ _ φ hv hΦ => ?_, fun k Φ u hu hΦ hΦu f => ?_, fun q₀ r₀ s hs => ?_⟩
  · -- (W1): the input is read on the last cube, that of `ω₁(□)`
    have h := hF2.reads_last k.1.2.1 Φ (hadm2 k Φ hΦ) f
    rw [hωΘ, RWalk.append_last]
    exact congrArg (errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1) k.1.2.2) h
  · -- (W1): the output vanishes off the first cube
    exact (bound_of_Bound (hprod k Φ hΦ)).1 f y hy
  · -- (W1): the bound
    exact (bound_of_Bound (hprod k Φ hΦ)).2 f y hy
  · -- (W2): locality
    rw [hωΘ, RWalk.append_X] at hEq
    have h1 := hA.local_quad k.1.1 Φ Φ' (hEq.mono Set.subset_union_left)
    have h2 : (Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1)) = (Γ k.1.2.1.1 Φ').comp (hMul (hbar k.1.2.1.1)) :=
      hF2.local_quad k.1.2.1 Φ Φ' (hEq.mono Set.subset_union_right)
    show (errOp (Aι k.1.1 Φ) _ _ _).comp ((Γ k.1.2.1.1 Φ).comp _) = (errOp (Aι k.1.1 Φ') _ _ _).comp _
    rw [h1, h2]
  · -- (W2): holomorphy
    have h1 := hA.holo k.1.1 U v φ hv (hadm1 k _ hΦ)
    have h2 : AnalyticAt ℂ (fun w => (Γ k.1.2.1.1 (Quad.move U (v + φ w))).comp (hMul (hbar k.1.2.1.1))) 0 :=
      hF2.holo k.1.2.1 U v φ hv (hadm2 k _ hΦ)
    refine analyticAt_comp_clm ?_ h2
    unfold errOp
    cases k.1.2.2
    · simp only [Bool.false_eq_true, if_false]
      exact ((analyticAt_comp_clm h1 analyticAt_const).sub (analyticAt_comp_clm analyticAt_const h1)).neg
    · simp only [if_true]
      exact (analyticAt_comp_clm analyticAt_const (analyticAt_comp_clm analyticAt_const
        (analyticAt_comp_clm h1 analyticAt_const))).neg
  · -- (W2): covariance
    have h2 : (Γ k.1.2.1.1 (Φ.gauge u)).comp (hMul (hbar k.1.2.1.1)) ((dataKind (N := N) S).act u f) =
        (dataKind (N := N) S).act u ((Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1)) f) :=
      hF2.covariant k.1.2.1 Φ u hu (hadm2 k Φ hΦ) (hadm2 k _ hΦu) f
    have hAc := fun g => hA.covariant k.1.1 Φ u hu (hadm1 k Φ hΦ) (hadm1 k _ hΦu) g
    show (errOp (Aι k.1.1 (Φ.gauge u)) (hbar k.1.2.1.1) (Ssq k.1.2.1.1) k.1.2.2)
        (((Γ k.1.2.1.1 (Φ.gauge u)).comp (hMul (hbar k.1.2.1.1))) ((dataKind (N := N) S).act u f)) =
      (dataKind (N := N) S).act u ((errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1) k.1.2.2)
        (((Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1))) f))
    rw [h2]
    generalize (Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1)) f = g
    unfold errOp
    cases k.1.2.2
    · simp only [Bool.false_eq_true, if_false, ContinuousLinearMap.neg_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply]
      rw [hMul_act, hAc, hAc, hMul_act, ← act_sub, ← act_neg]
    · simp only [if_true, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply]
      rw [restr_act, hAc, restr_act, hMul_act, ← act_neg]
  · -- (W3): grouped by `ι`, the cubes `□` meeting the last cube of `ω(ι)` (at most `N''`), both kinds
    classical
    have hCΓ0 : 0 ≤ CΓ := by simpa using hF2.majorant q₀ r₀ ∅ (by simp)
    have hA0 : 0 ≤ A := by simpa using hA.majorant q₀ r₀ ∅ (by simp)
    have hN0 : 0 ≤ countN2 S.L RW := by unfold countN2; positivity
    have hρ0 : 0 ≤ Ch * S.L / (δ * (S.L : ℝ) ^ S.mM) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hb2 : ∀ sq, b₂ sq ≤ CΓ := fun sq => by
      have h := hF2.majorant sq.1 rs {sq} (fun sq' h' => by rw [Finset.mem_singleton.mp h']; exact hfirst₁ sq)
      simpa using h
    have hcount : ∀ ι : I, ((Finset.univ.filter fun sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} =>
        (enl sq.1 (rs + 4) ∩ enl (ω ι).last.1 ((ω ι).last.2 + 4)).Nonempty).card : ℝ) ≤ countN2 S.L RW := by
      intro ι
      have hl := (ω ι).mem _ (ω ι).last_mem
      have hc := card_meet_le hD hsep hl.1 hl.2
      have hle := Finset.card_le_card_of_injOn
        (fun sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} =>
          (sq.1, (⟨rs, Nat.lt_succ_of_le hrs⟩ : Fin (RW + 1))))
        (s := Finset.univ.filter fun sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} =>
          (enl sq.1 (rs + 4) ∩ enl (ω ι).last.1 ((ω ι).last.2 + 4)).Nonempty)
        (t := Finset.univ.filter fun pr : Cube S hM hR × Fin (RW + 1) =>
          (toDomainsDirichlet S hM hR hD).InD pr.1 ∧
            ∃ x, x ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4) ∧ x ∈ enl pr.1 (pr.2 + 4))
        (fun sq hsq => by
          obtain ⟨x, hx1, hx2⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hsq)).2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sq.2, x, hx2, hx1⟩))
        (fun sq _ sq' _ h => Subtype.ext (congrArg Prod.fst h))
      have h' : (Finset.univ.filter fun sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} =>
          (enl sq.1 (rs + 4) ∩ enl (ω ι).last.1 ((ω ι).last.2 + 4)).Nonempty).card ≤
          5 * (RW + 1) * (2 * (2 * RW + 10) * S.L ^ 2 + 1) ^ 4 := hle.trans hc
      unfold countN2
      exact_mod_cast h'
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Ch * S.L / (δ * (S.L : ℝ) ^ S.mM) := ⟨_, rfl⟩
    rw [← hρ] at hρ0
    obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = (S.toContSeq).c1 (1 / 4) θ * (S.L : ℝ) ^ q.natAbs := ⟨_, rfl⟩
    rw [← hC0] at hc0
    have hfib : ∀ ι ∈ s.image (fun k : ErrIdx ω Isq rs => k.1.1),
        ∑ k ∈ s with k.1.1 = ι, (S.toContSeq).c1 (1 / 4) θ * (S.L : ℝ) ^ q.natAbs * (8 * β k) * b₂ k.1.2.1 ≤
          C0 * 8 * CΓ * (τ + ρ) * countN2 S.L RW * b ι := by
      intro ι _
      obtain ⟨F, hF⟩ : ∃ F : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} × Bool → ℝ,
          ∀ x, F x = C0 * (8 * (if x.2 then τ * b ι else ρ * b ι)) * b₂ x.1 := ⟨_, fun _ => rfl⟩
      have hF0 : ∀ x, 0 ≤ F x := fun x => by
        rw [hF]
        refine mul_nonneg (mul_nonneg hc0 (mul_nonneg (by norm_num) ?_)) (hF2.b_nonneg _)
        split_ifs
        · exact mul_nonneg hτ (hA.b_nonneg _)
        · exact mul_nonneg hρ0 (hA.b_nonneg _)
      have hinj : Set.InjOn (fun k : ErrIdx ω Isq rs => (k.1.2.1, k.1.2.2))
          ((s.filter fun k => k.1.1 = ι : Finset _) : Set (ErrIdx ω Isq rs)) := by
        intro k hk k' hk' h
        have h1 := (Finset.mem_filter.mp hk).2
        have h1' := (Finset.mem_filter.mp hk').2
        simp only [Prod.mk.injEq] at h
        exact Subtype.ext (Prod.ext (h1.trans h1'.symm) (Prod.ext h.1 h.2))
      have hsub : (s.filter fun k => k.1.1 = ι).image (fun k : ErrIdx ω Isq rs => (k.1.2.1, k.1.2.2)) ⊆
          (Finset.univ.filter fun sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} =>
            (enl sq.1 (rs + 4) ∩ enl (ω ι).last.1 ((ω ι).last.2 + 4)).Nonempty) ×ˢ Finset.univ := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        have h1 := (Finset.mem_filter.mp hk).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        rw [← h1]
        exact k.2.1
      have e : ∑ k ∈ s with k.1.1 = ι, (S.toContSeq).c1 (1 / 4) θ * (S.L : ℝ) ^ q.natAbs * (8 * β k) *
          b₂ k.1.2.1 = ∑ x ∈ (s.filter fun k => k.1.1 = ι).image (fun k : ErrIdx ω Isq rs => (k.1.2.1, k.1.2.2)),
            F x := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun k hk => ?_
        have h1 := (Finset.mem_filter.mp hk).2
        rw [hF, hβ, hC0, hρ, h1]
      rw [e]
      calc _ ≤ ∑ x ∈ (Finset.univ.filter fun sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} =>
            (enl sq.1 (rs + 4) ∩ enl (ω ι).last.1 ((ω ι).last.2 + 4)).Nonempty) ×ˢ Finset.univ, F x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hF0 x
        _ = ∑ sq ∈ (Finset.univ.filter fun sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} =>
            (enl sq.1 (rs + 4) ∩ enl (ω ι).last.1 ((ω ι).last.2 + 4)).Nonempty), (F (sq, true) + F (sq, false)) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun sq _ => ?_
          rw [Fintype.sum_bool]
        _ ≤ ∑ sq ∈ (Finset.univ.filter fun sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} =>
            (enl sq.1 (rs + 4) ∩ enl (ω ι).last.1 ((ω ι).last.2 + 4)).Nonempty), C0 * 8 * CΓ * (τ + ρ) * b ι := by
          refine Finset.sum_le_sum fun sq _ => ?_
          rw [hF, hF]
          simp only [if_true, Bool.false_eq_true, if_false]
          have hb0 := hA.b_nonneg ι
          have hm : 0 ≤ C0 * 8 * (τ + ρ) * b ι := by positivity
          calc C0 * (8 * (τ * b ι)) * b₂ sq + C0 * (8 * (ρ * b ι)) * b₂ sq
              = C0 * 8 * (τ + ρ) * b ι * b₂ sq := by ring
            _ ≤ C0 * 8 * (τ + ρ) * b ι * CΓ := mul_le_mul_of_nonneg_left (hb2 sq) hm
            _ = _ := by ring
        _ = _ * (C0 * 8 * CΓ * (τ + ρ) * b ι) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ countN2 S.L RW * (C0 * 8 * CΓ * (τ + ρ) * b ι) :=
          mul_le_mul_of_nonneg_right (hcount ι) (by have := hA.b_nonneg ι; positivity)
        _ = _ := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : ErrIdx ω Isq rs => k.1.1)
      (t := s.image fun k : ErrIdx ω Isq rs => k.1.1) (fun k hk => Finset.mem_image_of_mem _ hk)]
    have hsumb : ∑ ι ∈ s.image (fun k : ErrIdx ω Isq rs => k.1.1), b ι ≤ A := by
      refine hA.majorant q₀ r₀ _ fun ι hι => ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hι
      have h := hs k hk
      rw [hωΘ, RWalk.append_first] at h
      exact h
    have hkey : τ + ρ ≤ Ch * S.L * ((δ * (S.L : ℝ) ^ S.mM)⁻¹ + τ) := by
      have h1 : 1 ≤ Ch * S.L := by nlinarith
      rw [hρ, mul_add, div_eq_mul_inv]
      nlinarith
    have hX : 0 ≤ C0 * 8 * CΓ * countN2 S.L RW := by positivity
    calc _ ≤ ∑ ι ∈ s.image (fun k : ErrIdx ω Isq rs => k.1.1), C0 * 8 * CΓ * (τ + ρ) * countN2 S.L RW * b ι :=
          Finset.sum_le_sum hfib
      _ = C0 * 8 * CΓ * (τ + ρ) * countN2 S.L RW * ∑ ι ∈ s.image (fun k : ErrIdx ω Isq rs => k.1.1), b ι := by
          rw [Finset.mul_sum]
      _ ≤ C0 * 8 * CΓ * (τ + ρ) * countN2 S.L RW * A :=
          mul_le_mul_of_nonneg_left hsumb (by positivity)
      _ = (C0 * 8 * CΓ * countN2 S.L RW * A) * (τ + ρ) := by ring
      _ ≤ (C0 * 8 * CΓ * countN2 S.L RW * A) * (Ch * S.L * ((δ * (S.L : ℝ) ^ S.mM)⁻¹ + τ)) :=
          mul_le_mul_of_nonneg_left hkey (mul_nonneg hX hA0)
      _ = _ := by rw [hC0]; ring

end FamilyI

end WalkFamilies
end CoreLean

end
