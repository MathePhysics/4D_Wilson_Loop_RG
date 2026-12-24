module

public import CoreLean.RetainedAdmissiblePair
public import CoreLean.RetainedAdmissiblePairTransports
public import CoreLean.MovedTransports

@[expose] public section

/-! The dressed chain product in the complex-pair estimate. -/

namespace CoreLean.RetainedAdmissiblePair

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  LatticePaths LatticeKappa RelativeAverage RetainedGauge RetainedInteriorParentChain
  NormedSpace BigOperators BlockPaths
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)

def decay (S : SeqDom) (p : BPt S) (j : ℕ) : ℝ := ((S.L : ℝ) ^ (p.val.1 - j))⁻¹

def PairChainStepData (S : SeqDom) (p : BPt S) (U W : Cfg[S]) (C₁ C₂ t' t : ℝ) : Prop :=
  ∀ j < p.val.1, ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
    let y := parent S j x
    let z := embedSite[S] j y
    let F := admissibleFactorData S .mean U W j
    let T₀ := transportFromParent S .mean U j x
    let T := blockTransport .mean F.1 z (hS S) (parentCoordinate S j x)
    BlockTransportCovariant .mean F.1 F.2 z (hS S) ∧
    (∃ Y Z : Mat, admissibleStepFactor S .mean U j F.1 y = expU (Complex.I • Y) ∧
      T * T₀⁻¹ = expU (Complex.I • Z) ∧ ‖Y‖ ≤ 7 * C₁ * t * decay S p j ∧
      ‖Z‖ ≤ 7 * C₁ * t * decay S p j) ∧
    (∀ X : Mat, ‖Ad T₀⁻¹ X‖ ≤ Real.exp ((4 * C₂ + 2 * C₁) * t' * decay S p j) * ‖X‖)

private def chain (S : SeqDom) (x : Fine[S]) : ∀ j, Level[S,j]
  | 0 => x
  | j + 1 => parent S j (chain S x j)

private theorem sum_decay (S : SeqDom) (p : BPt S) {σ : ℝ} (hσ : 0 ≤ σ)
    (hGeo : 1 + σ ≤ σ * (S.L : ℝ)) :
    ∀ m ≤ p.val.1, ∑ j ∈ Finset.range m, decay S p j ≤ σ * decay S p m := by
  have hLpos : 0 < (S.L : ℝ) := Nat.cast_pos.mpr S.Lpos
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg hσ (by unfold decay; positivity)
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ]
    have h₀ := ih (Nat.le_of_succ_le hm)
    have e : decay S p m = decay S p (m + 1) * (S.L : ℝ)⁻¹ := by
      unfold decay
      rw [← mul_inv, ← pow_succ, show p.val.1 - (m + 1) + 1 = p.val.1 - m by omega]
    have h₁ : (1 + σ) * (S.L : ℝ)⁻¹ ≤ σ := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hLpos).2 hGeo
    calc
      _ ≤ σ * decay S p m + decay S p m := add_le_add h₀ le_rfl
      _ = ((1 + σ) * (S.L : ℝ)⁻¹) * decay S p (m + 1) := by rw [e]; ring
      _ ≤ σ * decay S p (m + 1) := mul_le_mul_of_nonneg_right h₁ (by unfold decay; positivity)

private theorem unitExpProd_inverse (l : List Mat) :
    ((l.map expU).prod)⁻¹ = ((l.reverse.map Neg.neg).map expU).prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, _root_.inv_one, List.reverse_nil]
  | cons X l ih =>
    simp only [List.map_cons, List.prod_cons, _root_.mul_inv_rev, List.reverse_cons,
      List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, expU_inv, ih]

private theorem unitExpProd_norm_pair (l : List Mat) :
    let v := (l.map expU).prod
    ‖(v : Mat) - 1‖ ≤ Real.exp (l.map fun X => ‖X‖).sum - 1 ∧
      ‖(v⁻¹ : GLN) - (1 : Mat)‖ ≤ Real.exp (l.map fun X => ‖X‖).sum - 1 := by
  intro v
  have val_prod (l' : List Mat) : (((l'.map expU).prod : GLN) : Mat) = (l'.map exp).prod := by
    induction l' with
    | nil => rfl
    | cons X l' ih => simp only [List.map_cons, List.prod_cons, Units.val_mul, expU_val, ih]
  refine ⟨by dsimp only [v]; rw [val_prod]; exact norm_prod_exp_sub_one_le l, ?_⟩
  dsimp only [v]
  rw [unitExpProd_inverse, val_prod]
  simpa only [List.map_map, Function.comp_def, norm_neg, List.map_reverse, List.sum_reverse]
    using norm_prod_exp_sub_one_le (l.reverse.map Neg.neg)

private theorem pair_dressed_step (S : SeqDom) (p : BPt S) (U W : Cfg[S])
    {C₁ C₂ t' t : ℝ} (hData : PairChainStepData S p U W C₁ C₂ t' t)
    {j : ℕ} (hj : j < p.val.1) (x : Level[S,j]) (hx : levelPoint S j x ∈ S.Δy p.val) :
    let g := admissibleBlockRepresentative S .mean U W p
    let v := fun l => (admissibleFactorData S .mean U W l).2
    let a := transportFromParent S .mean U j x
    ∃ Y Z : Mat,
      g j x * v j x = a⁻¹ * (g (j + 1) (parent S j x) * v (j + 1) (parent S j x)) *
        expU (-(Complex.I • Y)) * expU (Complex.I • Z) * a ∧
      ‖Y‖ ≤ 7 * C₁ * t * decay S p j ∧ ‖Z‖ ≤ 7 * C₁ * t * decay S p j := by
  intro g v a
  let y := parent S j x
  let z := embedSite[S] j y
  let F := admissibleFactorData S .mean U W j
  let q := parentCoordinate S j x
  let T := blockTransport .mean F.1 z (hS S) q
  let step := admissibleStepFactor S .mean U j F.1 y
  obtain ⟨hCov, ⟨Y, Z, hY, hZ, hYn, hZn⟩, _⟩ := hData j hj x hx
  have hEq : ofs z (offP (hS S) q) = x :=
    (parentCoordinate_eq_ofs S (hj.trans_le p.property.1) x).symm
  have hT : transportFromParent S .mean W j x = v j z * T * (v j x)⁻¹ := by
    have hCov' := hCov q
    change blockTransport .mean (F.1.gauge F.2) z (hS S) q =
      v j z * T * (v j (ofs z (offP (hS S) q)))⁻¹ at hCov'
    rw [hEq, ← averaged_eq_gauge_factorData S .mean U W j (hj.trans_le p.property.1).le] at hCov'
    exact hCov'
  have hRec : g j x = a⁻¹ * g (j + 1) y * transportFromParent S .mean W j x := by
    unfold g admissibleBlockRepresentative
    rw [Axial.rep_of_lt hj]
  have hFactor : v (j + 1) y = v j z * step := rfl
  change step = expU (Complex.I • Y) at hY
  change T * a⁻¹ = expU (Complex.I • Z) at hZ
  refine ⟨Y, Z, ?_, hYn, hZn⟩
  change g j x * v j x = a⁻¹ * (g (j + 1) y * v (j + 1) y) *
    expU (-(Complex.I • Y)) * expU (Complex.I • Z) * a
  rw [hRec, hT, hFactor, ← expU_inv, ← hY, ← hZ]
  group

-- Conjugate each dressed step by its exact accumulated reference transport.
/-- The two signed and adjoint bounds with an explicit geometric sum budget. -/
private theorem admissible_pair_size_of_chain_budget [NeZero N] (S : SeqDom) (p : BPt S) (U W : Cfg[S])
    {c₄ C₁ C₂ t' t σ : ℝ} (hσ : 0 ≤ σ) (hσ₂ : σ ≤ 1 / 2)
    (hGeo : 1 + σ ≤ σ * (S.L : ℝ)) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ht' : 0 ≤ t') (ht : 0 ≤ t)
    (htb : pairSizeConstant c₄ C₁ C₂ * t ≤ 1)
    (htb' : pairSizeConstant c₄ C₁ C₂ * t' ≤ 1)
    (hData : PairChainStepData S p U W C₁ C₂ t' t)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    let u := admissibleTransformation S .mean U W x
    let ρ := 56 * σ * C₁ * t
    ‖(u : Mat) - 1‖ ≤ ρ ∧ ‖((u⁻¹ : GLN) : Mat) - 1‖ ≤ ρ ∧
    ∀ X : Mat, ‖Ad u X‖ ≤ (1 + 3 * ρ) * ‖X‖ ∧
      ‖Ad u⁻¹ X‖ ≤ (1 + 3 * ρ) * ‖X‖ := by
  let J := p.val.1
  let y := chain S x
  let a := fun j => transportFromParent S .mean U j (y j)
  let P : ℕ → GLN := fun j => Nat.rec (1 : GLN) (fun l b => a l * b) j
  let g := admissibleBlockRepresentative S .mean U W p
  let v := fun j => (admissibleFactorData S .mean U W j).2
  let f := fun j => g j (y j) * v j (y j)
  let h := fun j => (P j)⁻¹ * f j * P j
  let τ := fun j => 28 * C₁ * t * decay S p j
  let E := (4 * C₂ + 2 * C₁) * t'
  have hε : 0 ≤ E := by dsimp only [E]; positivity
  have hE : E ≤ 1 := by
    have ha : 4 * C₂ + 2 * C₁ ≤ pairSizeConstant c₄ C₁ C₂ :=
      (by linarith : 4 * C₂ + 2 * C₁ ≤ 32 * C₁ + 4 * C₂).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right ha ht').trans htb'
  have hSmall : 32 * C₁ * t ≤ 1 := by
    have he : 32 * C₁ ≤ pairSizeConstant c₄ C₁ C₂ :=
      (by linarith : 32 * C₁ ≤ 32 * C₁ + 4 * C₂).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right he ht).trans htb
  have hMem : ∀ j ≤ J, levelPoint S j (y j) ∈ S.Δy p.val := by
    intro j
    induction j with
    | zero => intro _; exact hx
    | succ j ih =>
      intro hj
      have hj' : j < p.val.1 := by exact Nat.lt_of_succ_le hj
      exact parent_mem_determining_block S p hj' (y j) (ih hj'.le)
  have hTop : h J = 1 := by
    have he := at_top_eq_centre S p (y J) (hMem J le_rfl)
    have hf : f J = 1 := by
      unfold f
      rw [he]
      change Axial.rep _ (parent S) _ _ _ J _ * _ = _
      rw [Axial.rep_of_ge le_rfl]
      exact inv_mul_cancel _
    simp only [h, hf, mul_one, inv_mul_cancel]
  have hP : ∀ m ≤ J, ∀ X : Mat, ‖Ad (P m)⁻¹ X‖ ≤
      Real.exp (E * ∑ j ∈ Finset.range m, decay S p j) * ‖X‖ := by
    intro m
    induction m with
    | zero =>
      intro _ X
      simp only [P, Nat.rec_zero, _root_.inv_one, Ad_one, Finset.range_zero, Finset.sum_empty,
        mul_zero, Real.exp_zero, one_mul, le_rfl]
    | succ m ih =>
      intro hm X
      have hm' := Nat.lt_of_succ_le hm
      have hAd := (hData m hm' (y m) (hMem m hm'.le)).2.2 X
      change ‖Ad (a m)⁻¹ X‖ ≤ Real.exp (E * decay S p m) * ‖X‖ at hAd
      rw [show P (m + 1) = a m * P m from rfl, _root_.mul_inv_rev, Ad_mul, Finset.sum_range_succ]
      refine (ih hm'.le _).trans ?_
      rw [mul_add, Real.exp_add]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hAd
        (Real.exp_pos (E * ∑ j ∈ Finset.range m, decay S p j)).le
  have hPrefix (m : ℕ) (hm : m ≤ J) (X : Mat) : ‖Ad (P m)⁻¹ X‖ ≤ 2 * ‖X‖ := by
    have hsum := sum_decay S p hσ hGeo m hm
    have hL' : 1 ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
    have hDecay : decay S p m ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL')
    have hτ : (∑ j ∈ Finset.range m, decay S p j) ≤ σ := hsum.trans
      (mul_le_of_le_one_right hσ hDecay)
    have hLog : E * (∑ j ∈ Finset.range m, decay S p j) < Real.log 2 := by
      have e : E * (∑ j ∈ Finset.range m, decay S p j) ≤ σ :=
        (mul_le_mul_of_nonneg_left hτ hε).trans (mul_le_of_le_one_left hσ hE)
      exact e.trans_lt (hσ₂.trans_lt ((by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9))
    have hE' := Real.exp_lt_exp.2 hLog
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hE'
    exact (hP m hm X).trans (mul_le_mul_of_nonneg_right hE'.le (norm_nonneg X))
  have hProd : ∀ j ≤ J, ∃ l : List Mat, h j = (l.map expU).prod ∧
      (l.map fun X => ‖X‖).sum ≤ ∑ m ∈ Finset.Ico j J, τ m := by
    intro j hj
    refine Nat.decreasingInduction' (motive := fun l => ∃ s : List Mat, h l = (s.map expU).prod ∧
      (s.map fun X => ‖X‖).sum ≤ ∑ m ∈ Finset.Ico l J, τ m) ?_ hj ?_
    · intro l hl _ ih
      obtain ⟨Y, Z, hStep, hYn, hZn⟩ := pair_dressed_step S p U W hData hl (y l) (hMem l hl.le)
      change f l = (a l)⁻¹ * f (l + 1) * expU (-(Complex.I • Y)) * expU (Complex.I • Z) * a l at hStep
      let B := (P (l + 1))⁻¹
      let Y' := Ad B (-(Complex.I • Y))
      let Z' := Ad B (Complex.I • Z)
      have hh : h l = h (l + 1) * expU Y' * expU Z' := by
        dsimp only [h, Y', Z']
        rw [hStep, expU_Ad, expU_Ad]
        dsimp only [B]
        rw [show P (l + 1) = a l * P l from rfl]
        group
      obtain ⟨s, hs, hsn⟩ := ih
      refine ⟨s ++ [Y', Z'], ?_, ?_⟩
      · rw [hh, hs]; simp only [List.map_append, List.prod_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      · have hY' := hPrefix (l + 1) (Nat.succ_le_of_lt hl) (-(Complex.I • Y))
        have hZ' := hPrefix (l + 1) (Nat.succ_le_of_lt hl) (Complex.I • Z)
        change ‖Y'‖ ≤ _ at hY'
        change ‖Z'‖ ≤ _ at hZ'
        simp only [norm_neg, CoreLean.norm_I_smul] at hY' hZ'
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        rw [show Finset.Ico l J = insert l (Finset.Ico (l + 1) J) from
          (Finset.insert_Ico_add_one_left_eq_Ico hl).symm,
          Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
        dsimp only [τ]
        linarith
    · exact ⟨[], by simpa using hTop, by simp⟩
  obtain ⟨l, hl, hln⟩ := hProd 0 (Nat.zero_le _)
  have hSum : (l.map fun X => ‖X‖).sum ≤ 28 * σ * C₁ * t := by
    apply hln.trans
    rw [show Finset.Ico 0 J = Finset.range J from by
      ext j; simp [Finset.mem_Ico, Finset.mem_range]]
    change (∑ j ∈ Finset.range J, 28 * C₁ * t * decay S p j) ≤ _
    rw [← Finset.mul_sum]
    have hs := sum_decay S p hσ hGeo J le_rfl
    have he : decay S p J = 1 := by
      simp only [J, decay, Nat.sub_self, pow_zero, _root_.inv_one]
    rw [he, mul_one] at hs
    calc
      _ ≤ (28 * C₁ * t) * σ := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have hρ : 56 * σ * C₁ * t ≤ 1 := by
    calc 56 * σ * C₁ * t ≤ 56 * (1 / 2) * C₁ * t := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hσ₂ (by norm_num)) hC₁) ht
      _ = 28 * C₁ * t := by norm_num
      _ ≤ 32 * C₁ * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hC₁) ht
      _ ≤ 1 := hSmall
  have hNear : Real.exp (l.map fun X => ‖X‖).sum - 1 ≤ 56 * σ * C₁ * t := by
    have hct : 0 ≤ 28 * σ * C₁ * t := by positivity
    have hct' : 28 * σ * C₁ * t ≤ 1 := by linarith only [hρ]
    have hNear' := exp_sub_one_le_two_mul hct le_rfl hct'
    exact (sub_le_sub_right (Real.exp_le_exp.2 hSum) 1).trans (hNear'.trans (by linarith only []))
  intro u ρ
  have hu : h 0 = u := by
    unfold u admissibleTransformation
    rw [determiningBlockOfFine_eq S x p hx]
    change (1 : GLN)⁻¹ * (g 0 x * 1) * 1 = g 0 x
    simp
  have hb := unitExpProd_norm_pair l
  rw [← hl, hu] at hb
  have hu₁ := hb.1.trans hNear
  have hu₂ := hb.2.trans hNear
  have hn (q : GLN) (hq : ‖(q : Mat) - 1‖ ≤ ρ) : ‖(q : Mat)‖ ≤ 1 + ρ := by
    have e := norm_add_le ((q : Mat) - 1) (1 : Mat)
    rw [sub_add_cancel, norm_one] at e
    linarith only [e, hq]
  have ht0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have ht1 : ρ ≤ 1 := hρ
  have hAdj (q : GLN) (h₁ : ‖(q : Mat)‖ ≤ 1 + ρ)
      (h₂ : ‖((q⁻¹ : GLN) : Mat)‖ ≤ 1 + ρ) (X : Mat) :
      ‖Ad q X‖ ≤ (1 + 3 * ρ) * ‖X‖ := by
    have e : (1 + ρ) * (1 + ρ) ≤ 1 + 3 * ρ := by nlinarith only [mul_le_mul_of_nonneg_left ht1 ht0]
    calc
      _ ≤ ‖(q : Mat)‖ * ‖X‖ * ‖((q⁻¹ : GLN) : Mat)‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ (1 + ρ) * ‖X‖ * (1 + ρ) := by gcongr
      _ = (1 + ρ) * (1 + ρ) * ‖X‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e (norm_nonneg X)
  exact ⟨hu₁, hu₂, fun X => ⟨hAdj u (hn u hu₁) (hn u⁻¹ hu₂) X,
    hAdj u⁻¹ (hn u⁻¹ hu₂) (by simpa only [inv_inv] using hn u hu₁) X⟩⟩

/-- The original large-spacing bound follows from the tighter geometric budget. -/
theorem admissible_pair_size_of_chain_data [NeZero N] (S : SeqDom) (p : BPt S) (U W : Cfg[S])
    {c₄ C₁ C₂ t' t : ℝ} (hL : 11 ≤ S.L) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ht' : 0 ≤ t') (ht : 0 ≤ t)
    (htb : pairSizeConstant c₄ C₁ C₂ * t ≤ 1)
    (htb' : pairSizeConstant c₄ C₁ C₂ * t' ≤ 1)
    (hData : PairChainStepData S p U W C₁ C₂ t' t)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    let u := admissibleTransformation S .mean U W x
    ‖(u : Mat) - 1‖ ≤ 12 * C₁ * t ∧ ‖((u⁻¹ : GLN) : Mat) - 1‖ ≤ 12 * C₁ * t ∧
    ∀ X : Mat, ‖Ad u X‖ ≤ (1 + 36 * C₁ * t) * ‖X‖ ∧
      ‖Ad u⁻¹ X‖ ≤ (1 + 36 * C₁ * t) * ‖X‖ := by
  have hL' : (11 : ℝ) ≤ S.L := by exact_mod_cast hL
  obtain ⟨hu, hu', hAd⟩ := admissible_pair_size_of_chain_budget S p U W (σ := 1 / 10)
    (by norm_num) (by norm_num) (by linarith only [hL']) hC₁ hC₂ ht' ht htb htb' hData x hx
  have hρ : 56 * (1 / 10 : ℝ) * C₁ * t ≤ 12 * C₁ * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hC₁) ht
  refine ⟨hu.trans hρ, hu'.trans hρ, fun X => ?_⟩
  have hCoef : 1 + 3 * (56 * (1 / 10 : ℝ) * C₁ * t) ≤ 1 + 36 * C₁ * t := by
    calc
      _ ≤ 1 + 3 * (12 * C₁ * t) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hρ (by norm_num))
      _ = _ := by ring
  have hb := mul_le_mul_of_nonneg_right hCoef (norm_nonneg X)
  exact ⟨(hAd X).1.trans hb, (hAd X).2.trans hb⟩

/-- The same chain argument works on every odd lattice spacing at least three. -/
theorem admissible_pair_size_of_chain_data_ge_three [NeZero N] (S : SeqDom) (p : BPt S) (U W : Cfg[S])
    {c₄ C₁ C₂ t' t : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ht' : 0 ≤ t') (ht : 0 ≤ t)
    (htb : pairSizeConstant c₄ C₁ C₂ * t ≤ 1)
    (htb' : pairSizeConstant c₄ C₁ C₂ * t' ≤ 1)
    (hData : PairChainStepData S p U W C₁ C₂ t' t)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    let u := admissibleTransformation S .mean U W x
    ‖(u : Mat) - 1‖ ≤ 28 * C₁ * t ∧ ‖((u⁻¹ : GLN) : Mat) - 1‖ ≤ 28 * C₁ * t ∧
    ∀ X : Mat, ‖Ad u X‖ ≤ (1 + 3 * (28 * C₁ * t)) * ‖X‖ ∧
      ‖Ad u⁻¹ X‖ ≤ (1 + 3 * (28 * C₁ * t)) * ‖X‖ := by
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have h := admissible_pair_size_of_chain_budget S p U W (σ := 1 / 2)
    (by norm_num) le_rfl (by linarith only [hL]) hC₁ hC₂ ht' ht htb htb' hData x hx
  simpa only [show 56 * (1 / 2 : ℝ) = 28 by norm_num] using h

end
end CoreLean.RetainedAdmissiblePair
