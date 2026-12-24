module

public import CoreLean.PolarisationIso
public import CoreLean.PolTorusMoments
public import CoreLean.RetainedUnitLatticeInverse

@[expose] public section

/-! # `prop:polarisation`(iv): the kernel `Π_{μν}(x)`

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(iv): "By (ii), `Π(b, ⟨0, a_je_μ⟩) = Π_{μν}(x)` for
`b = ⟨x, x + a_je_ν⟩`, and (iii) with `b' = ⟨0, a_je_μ⟩` reads `Σ_{x,ν}Π_{μν}(x)(λ(x + a_je_ν) − λ(x)) = 0`", and
"`Π_{μν}(x) = ε_με_νΠ_{πμ,πν}(rx + s)`, `s ≔ ½(1 − ε_μ)a_je_{πμ} − ½(1 − ε_ν)a_je_{πν}`".

The bonds of the layer of the polarisation are the bonds `⟨x, x + a_je_ν⟩` of the level `j`, one for each site `x`
and direction `ν` (`zoneBond_bijective`), with the ends `x` and `x + e_ν` (`crd_bondMinus`, `crd_bondPlus`). For
coefficients `Π(b, b')`:
* the kernel `Π_{μν}(x) ≔ Π(⟨0, e_μ⟩, ⟨x, x + e_ν⟩)` (`polK`);
* the Ward identity (iii), read for functions of the sites of the level `j` and for the real and the imaginary parts
  (`polK_ward`);
* the symmetries: the isometry `x ↦ rx + t_L`, `(rx)_{πκ} = ε_κx_κ`, `t_L = ½(1 − ε_μ)e_{πμ}`, maps `⟨0, e_μ⟩` to
  `⟨0, e_{πμ}⟩` and `⟨x, x + e_ν⟩` to `⟨rx + s, rx + s + e_{πν}⟩`, with the signs `ε_μ`, `ε_ν` (`lbImg_zoneBond`,
  `bondImg_kernel`), so (ii) gives `Π_{μν}(x) = ε_με_νΠ_{πμ,πν}(rx + s)` (`polK_sym`);
* the decay (i) at the distance `a_j|n(x)|_∞` (`polK_decay`).
* `zoneBond_bijective`, `crd_bondMinus`, `crd_bondPlus`, `polK`, `polK_ward`, `signPerm`, `lbImg_zoneBond`,
  `bondImg_kernel`, `polK_sym`, `polK_decay`. -/

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages Polarisation

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

theorem zoneBond_bijective :
    Function.Bijective (fun p : Site (nn (hS S) S.mT S.k j) × Fin 4 => zoneBond S Q hj p.1 p.2) := by
  refine ⟨fun p q e => ?_, fun c => ?_⟩
  swap
  · obtain ⟨y, κ, h⟩ : ∃ y κ, c = zoneBond S Q hj y κ := ⟨_, _, eq_zoneBond S Q hj c⟩
    exact ⟨(y, κ), h.symm⟩
  have e1 := congrArg Subtype.val e
  simp only [zoneBond, Prod.mk.injEq] at e1
  obtain ⟨-, e2⟩ := e1
  obtain ⟨e3, e4⟩ := Prod.mk.inj e2
  exact Prod.ext (CoreLean.RetainedUnit.levelPoint_injective S hj e3) e4

theorem crd_bondMinus (y : Site (nn (hS S) S.mT S.k j)) (κ : Fin 4) :
    crd S j (S.ef (bondMinus (zoneT S Q univ j hj) (zoneBond S Q hj y κ))) = y := by
  show crd S j (S.ef (crd S 0 (levelPoint S j y))) = y
  rw [BlockFormDirichlet.LayerBump.ef_crd0 S (SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hj y)),
    RetainedInteriorStraddling.levelCoordinates S hj]

theorem crd_bondPlus (y : Site (nn (hS S) S.mT S.k j)) (κ : Fin 4) :
    crd S j (S.ef (bondPlus (zoneT S Q univ j hj) (zoneBond S Q hj y κ))) = y + unit _ κ := by
  have hb : S.bend j (levelPoint S j y) κ = levelPoint S j (y + unit _ κ) := by
    rw [RetainedInteriorStraddling.levelPoint_step S hj, SFBounds.bend_eq_step]
  show crd S j (S.ef (crd S 0 (S.bend j (levelPoint S j y) κ))) = y + unit _ κ
  rw [hb, BlockFormDirichlet.LayerBump.ef_crd0 S (SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hj _)),
    RetainedInteriorStraddling.levelCoordinates S hj]

/-- **The kernel** `Π_{μν}(x) = Π(⟨0, e_μ⟩, ⟨x, x + e_ν⟩)`. -/
def polK (Pc : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) (μ ν : Fin 4) (x : Site (nn (hS S) S.mT S.k j)) : ℂ :=
  Pc (zoneBond S Q hj 0 μ) (zoneBond S Q hj x ν)

/-- **The Ward identity of the kernel**, for the real and the imaginary parts. -/
theorem polK_ward (Pc : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) (hsym : ∀ b b', Pc b b' = Pc b' b)
    (hward : ∀ (lam : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℂ) (b' : LBond (zoneT S Q univ j hj)),
      ∑ b, Pc b b' * (lam (bondPlus (zoneT S Q univ j hj) b) - lam (bondMinus (zoneT S Q univ j hj) b)) = 0)
    (μ : Fin 4) (lam : Site (nn (hS S) S.mT S.k j) → ℝ) :
    ∑ x, ∑ ν, (polK S Q hj Pc μ ν x).re * (lam (x + Pi.single ν 1) - lam x) = 0 ∧
      ∑ x, ∑ ν, (polK S Q hj Pc μ ν x).im * (lam (x + Pi.single ν 1) - lam x) = 0 := by
  classical
  have h := hward (fun z => (lam (crd S j (S.ef z)) : ℂ)) (zoneBond S Q hj 0 μ)
  rw [← (zoneBond_bijective S Q hj).sum_comp, Fintype.sum_prod_type] at h
  simp only [crd_bondMinus, crd_bondPlus, hsym _ (zoneBond S Q hj 0 μ)] at h
  have h' : ∑ x, ∑ ν, polK S Q hj Pc μ ν x * ((lam (x + Pi.single ν 1) - lam x : ℝ) : ℂ) = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [Complex.ofReal_sub]
    rfl
  constructor
  · have := congrArg Complex.re h'
    simpa only [Complex.re_sum, Complex.re_mul_ofReal, Complex.zero_re] using this
  · have := congrArg Complex.im h'
    simpa only [Complex.im_sum, Complex.im_mul_ofReal, Complex.zero_im] using this

/-- The signed permutation `(rx)_{πκ} = ε_κx_κ`. -/
def signPerm (ε : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : SignedPerm := ⟨π, fun κ => decide (ε κ = -1)⟩

omit [NeZero N] in
lemma signPerm_sgn {m : ℕ} {ε : Fin 4 → ℤ} (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (κ : Fin 4) :
    (signPerm ε π).sgn (n := m) κ = (ε κ : ZMod m) := by
  unfold SignedPerm.sgn signPerm
  rcases hε κ with h | h <;> simp [h]

omit [NeZero N] in
lemma lbSign_signPerm {ε : Fin 4 → ℤ} (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (T : SeqDom) (c : LBond T) :
    lbSign (signPerm ε π) T c = (ε c.val.2.2 : ℂ) := by
  unfold lbSign signPerm
  rcases hε c.val.2.2 with h | h <;> simp [h]

/-- The translation `t_L = ½(1 − ε_μ)e_{πμ}` of the level `j`. -/
def transL (ε : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (μ : Fin 4) : Site (nn (hS S) S.mT S.k j) :=
  fun i => (((if ε μ = 1 then 0 else Pi.single (π μ) 1 : Fin 4 → ℤ) i : ℤ) : ZMod _)

omit [NeZero N] in
/-- The image of the bond `⟨0, e_μ⟩` is `⟨0, e_{πμ}⟩`. -/
lemma bondImg_zero {ε : Fin 4 → ℤ} (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (μ : Fin 4) :
    (signPerm ε π).bondImg (transL S ε π μ) (μ, (0 : Site (nn (hS S) S.mT S.k j))) = (π μ, 0) := by
  unfold SignedPerm.bondImg
  rcases hε μ with h | h
  · simp only [signPerm, h, show ¬ ((1 : ℤ) = -1) by norm_num, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine Prod.ext rfl (funext fun i => ?_)
    simp [SignedPerm.apply, transL, h]
  · simp only [signPerm, h, decide_true, ↓reduceIte]
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [SignedPerm.apply, transL, h, show ¬ ((-1 : ℤ) = 1) by norm_num, ↓reduceIte, Pi.add_apply,
      Pi.sub_apply, Pi.zero_apply, mul_zero, zero_add, unit, Pi.single_apply]
    split_ifs <;> simp

omit [NeZero N] in
/-- The image of the bond `⟨x, x + e_ν⟩` is `⟨rx + s, rx + s + e_{πν}⟩`. -/
lemma bondImg_kernel {ε : Fin 4 → ℤ} (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (μ ν : Fin 4)
    (x : Site (nn (hS S) S.mT S.k j)) :
    (signPerm ε π).bondImg (transL S ε π μ) (ν, x) = (π ν, rT ε hε π (shiftv ε π μ ν) x) := by
  have hs : ∀ i, (signPerm ε π).apply x i = (ε (π.symm i) : ZMod _) * x (π.symm i) := fun i => by
    unfold SignedPerm.apply; rw [signPerm_sgn hε]; rfl
  have hr : ∀ i, rT ε hε π (shiftv ε π μ ν) x i =
      (ε (π.symm i) : ZMod _) * x (π.symm i) + ((shiftv ε π μ ν i : ℤ) : ZMod _) := fun i => rfl
  have hsing : ∀ (a : Fin 4) (i : Fin 4), (((Pi.single a (1 : ℤ) : Fin 4 → ℤ) i : ℤ) : ZMod (nn (hS S) S.mT S.k j)) =
      (Pi.single a (1 : ZMod (nn (hS S) S.mT S.k j)) : Fin 4 → ZMod _) i := fun a i => by
    rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
  rcases hε ν with hν | hν
  · have hn : (signPerm ε π).neg ν = false := by simp [signPerm, hν]
    simp only [SignedPerm.bondImg, hn, Bool.false_eq_true, ↓reduceIte]
    refine Prod.ext rfl (funext fun i => ?_)
    show (signPerm ε π).apply x i + transL S ε π μ i = rT ε hε π (shiftv ε π μ ν) x i
    rw [hs, hr]
    simp only [shiftv, transL, hν, ↓reduceIte, Pi.sub_apply, Pi.zero_apply, sub_zero]
  · have hn : (signPerm ε π).neg ν = true := by simp [signPerm, hν]
    simp only [SignedPerm.bondImg, hn, ↓reduceIte]
    refine Prod.ext rfl (funext fun i => ?_)
    show (signPerm ε π).apply x i + transL S ε π μ i - unit _ (π ν) i = rT ε hε π (shiftv ε π μ ν) x i
    rw [hs, hr]
    simp only [shiftv, transL, hν, show ¬ ((-1 : ℤ) = 1) by norm_num, ↓reduceIte, Pi.sub_apply, Int.cast_sub,
      hsing, unit]
    ring

/-- **The image of a bond of the layer under an isometry.** -/
lemma lbImg_zoneBond (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))} (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j)
    {tL : Site (nn (hS S) S.mT S.k j)} (htL : SignedPerm.levelTrans S j t = tL)
    (y : Site (nn (hS S) S.mT S.k j)) (κ : Fin 4) :
    P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) (zoneBond S Q hj y κ) =
      zoneBond S Q hj (P.bondImg tL (κ, y)).2 (P.bondImg tL (κ, y)).1 := by
  refine Subtype.ext ?_
  show (j, levelPoint S j (P.bondImg (SignedPerm.levelTrans S j t) (κ, crd S j (levelPoint S j y))).2,
      (P.bondImg (SignedPerm.levelTrans S j t) (κ, crd S j (levelPoint S j y))).1) = _
  rw [RetainedInteriorStraddling.levelCoordinates S hj, htL]
  rfl

/-- **The symmetries of the kernel**: `Π_{μν}(x) = ε_με_νΠ_{πμ,πν}(rx + s)`, from (ii). -/
theorem polK_sym (Pc : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hcoeff : ∀ (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))} (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j) (c c' : LBond (zoneT S Q univ j hj)),
      Pc (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) c) (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) c') =
        lbSign P (zoneT S Q univ j hj) c * lbSign P (zoneT S Q univ j hj) c' * Pc c c')
    {ε : Fin 4 → ℤ} (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (μ ν : Fin 4) (x : Site (nn (hS S) S.mT S.k j)) :
    polK S Q hj Pc μ ν x = (ε μ : ℂ) * (ε ν : ℂ) * polK S Q hj Pc (π μ) (π ν) (rT ε hε π (shiftv ε π μ ν) x) := by
  have hmem : levelPoint S j (transL S (j := j) ε π μ) ∈ S.TL j :=
    levelPoint_mem_lattice S hj _
  have hef : S.ef (crd S 0 (levelPoint S j (transL S (j := j) ε π μ))) = levelPoint S j (transL S (j := j) ε π μ) :=
    BlockFormDirichlet.LayerBump.ef_crd0 S (SFBounds.T_zero_of_mem S hmem)
  have ht : (zoneT S Q univ j hj).ef (crd S 0 (levelPoint S j (transL S (j := j) ε π μ))) ∈ (zoneT S Q univ j hj).TL j := by
    show S.ef (crd S 0 (levelPoint S j (transL S (j := j) ε π μ))) ∈ S.TL j
    rw [hef]; exact hmem
  have hlev : SignedPerm.levelTrans S j (crd S 0 (levelPoint S j (transL S (j := j) ε π μ))) = transL S ε π μ := by
    unfold SignedPerm.levelTrans
    rw [hef, RetainedInteriorStraddling.levelCoordinates S hj]
  have h := hcoeff (signPerm ε π) ht (zoneBond S Q hj 0 μ) (zoneBond S Q hj x ν)
  have e0 := lbImg_zoneBond S Q hj (signPerm ε π) ht hlev 0 μ
  have ex := lbImg_zoneBond S Q hj (signPerm ε π) ht hlev x ν
  rw [bondImg_zero S hε] at e0
  rw [bondImg_kernel S hε] at ex
  rw [e0, ex, lbSign_signPerm hε, lbSign_signPerm hε] at h
  have hμ : (ε μ : ℂ) * (ε μ : ℂ) = 1 := by rw [← Int.cast_mul, sign_sq hε, Int.cast_one]
  have hν : (ε ν : ℂ) * (ε ν : ℂ) = 1 := by rw [← Int.cast_mul, sign_sq hε, Int.cast_one]
  unfold polK
  rw [h]
  show Pc (zoneBond S Q hj 0 μ) (zoneBond S Q hj x ν) =
    (ε μ : ℂ) * (ε ν : ℂ) * ((ε μ : ℂ) * (ε ν : ℂ) * Pc (zoneBond S Q hj 0 μ) (zoneBond S Q hj x ν))
  linear_combination (-(ε ν : ℂ) * (ε ν : ℂ) * Pc (zoneBond S Q hj 0 μ) (zoneBond S Q hj x ν)) * hμ -
    Pc (zoneBond S Q hj 0 μ) (zoneBond S Q hj x ν) * hν

/-- **The decay of the kernel**, from (i): `|Π_{μν}(y)| ⩽ Ae^{−δ|n(y)_i|}`. -/
theorem polK_decay (Pc : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) {A δ : ℝ} (hδ : 0 ≤ δ)
    (hdec : ∀ b b' : LBond (zoneT S Q univ j hj), ‖Pc b b'‖ ≤ A * Real.exp (-δ * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)))
    (μ ν : Fin 4) (y : Site (nn (hS S) S.mT S.k j)) (i : Fin 4) :
    ‖polK S Q hj Pc μ ν y‖ ≤ A * Real.exp (-δ * |(nc y i : ℝ)|) := by
  have h := hdec (zoneBond S Q hj 0 μ) (zoneBond S Q hj y ν)
  have hA : 0 ≤ A := by
    have := (norm_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hd : dist (zoneBond S Q hj 0 μ).val.2.1 (zoneBond S Q hj y ν).val.2.1 / sp S.L S.k j =
      (Blocks.dinf 0 y : ℝ) := by
    show dist (levelPoint S j 0) (levelPoint S j y) / sp S.L S.k j = _
    rw [RetainedUnit.dist_levelPoint S hj, mul_div_assoc, div_self hsp.ne', mul_one]
  have hc : |(nc y i : ℝ)| ≤ (Blocks.dinf 0 y : ℝ) := by
    have h1 := Blocks.cd_le_dinf (0 : Site (nn (hS S) S.mT S.k j)) y i
    rw [Pi.zero_apply, zero_sub, Blocks.cd_neg] at h1
    have h2 : |(nc y i : ℝ)| = ((Blocks.cd (y i) : ℕ) : ℝ) := by
      show |(((y i).valMinAbs : ℤ) : ℝ)| = (((y i).valMinAbs.natAbs : ℕ) : ℝ)
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h2]; exact_mod_cast h1
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)
  rw [hd]
  nlinarith only [hc, hδ]

end RetainedSmallField
end CoreLean

end
