module

public import CoreLean.GaussMarg
public import CoreLean.StepActFact
public import CoreLean.StepActGridOps

@[expose] public section

/-! # The conditioned integral of an activity under a grid map

BALABAN_CORE.tex, proof of `prop:activity-locality`: the matrices `Q(s)` and `B(s)` of an activity have, at corresponding
bonds, the same entries for two steps with a grid map; the source `B(s)X` reads only the variables `X` on the bonds with the
first end in the interior of `P`, which correspond; hence the integrals `f(s)` of `def:fluctuation-activities`(iv) agree.
* `WGrid.cixE`: the bijection of the coordinates; `WGrid.transportD_dl`, `WGrid.transportD_prj`;
* `ActStep.u₀_inner`: the bonds of `S_0` have their first ends in the interior of `P`; `ActStep.gen_off`: an operator with
  parameters vanishes at the functions which vanish on the walks;
* `ActGrid.Full`: the data of the two activities; `Full.Qs_map`, `Full.Bs_map`, `Full.fI_map`. -/

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing LatticePaths Contracted Contracted.Grid
  GridMaps ComplexGauss BlockFormDirichlet BlockFormDirichlet.LayerBump ActStep RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The coordinates -/

namespace GridMaps.WGrid

variable (W : WGrid) {GG : GaugeGroup N} (hG : GG.LieInput) {R : Set (LBond W.T)} {R' : Set (LBond W.T')}
  (h : ∀ (c : LBond W.T) (hc : initialFine W.T c ∈ W.X), c ∈ R ↔ W.lbMap c hc ∈ R')

/-- **The bijection of the coordinates** at the bonds of `R` and `R'` with the first ends in `X` and `τ(X)`. -/
def cixE : {k : Cix hG R // initialFine W.T k.1.1 ∈ W.X} ≃ {k : Cix hG R' // initialFine W.T' k.1.1 ∈ W.τ.map '' W.X} :=
  Equiv.ofBijective (fun k => ⟨(⟨W.lbMap k.1.1.1 k.2, (h _ k.2).1 k.1.1.2⟩, k.1.2),
    ⟨_, k.2, (W.initialFine_lbMap k.1.1.1 k.2).symm⟩⟩) (by
    constructor
    · rintro ⟨⟨⟨c, hc⟩, a⟩, hx⟩ ⟨⟨⟨c', hc'⟩, a'⟩, hx'⟩ he
      have h1 : W.lbMap c hx = W.lbMap c' hx' := congrArg (fun k => k.1.1.1) he
      have h2 : a = a' := congrArg (fun k => k.1.2) he
      have h3 := W.lbMap_inj hx hx' h1
      subst h3; subst h2; rfl
    · rintro ⟨⟨⟨c', hc'⟩, a⟩, x, hx, he⟩
      obtain ⟨c, hc, rfl⟩ := W.lbMap_surj c' hx he.symm
      exact ⟨⟨(⟨c, (h c hc).2 hc'⟩, a), hc⟩, rfl⟩)

/-- **The transport of `e_{c,a}`.** -/
lemma transportD_dl (c : LBond W.T) (hc : initialFine W.T c ∈ W.X) (a : Fin (Module.finrank ℝ (HS hG))) :
    W.transportD (dl hG c a) = dl hG (W.lbMap c hc) a := by
  funext c'
  by_cases hi : ∃ d, ∃ hd : initialFine W.T d ∈ W.X, W.lbMap d hd = c'
  · obtain ⟨d, hd, rfl⟩ := hi
    rw [W.transportD_map _ d hd]
    unfold dl
    by_cases hdc : d = c
    · subst hdc; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hdc, ite_eq_right fun h' => hdc (W.lbMap_inj hd hc h')]
  · rw [W.transportD_nmem _ hi]
    exact (ite_eq_right fun h' => hi ⟨c, hc, h'.symm⟩).symm

include h in
/-- **The transport of the values at the bonds of `R`.** -/
lemma transportD_prj (g : LBond W.T → Mat) : W.transportD (prj hG R g) = prj hG R' (W.transportD g) := by
  funext c'
  by_cases hi : ∃ d, ∃ hd : initialFine W.T d ∈ W.X, W.lbMap d hd = c'
  · obtain ⟨d, hd, rfl⟩ := hi
    unfold prj
    rw [W.transportD_map _ d hd, W.transportD_map _ d hd]
    exact if_congr (h d hd) rfl rfl
  · unfold prj
    rw [W.transportD_nmem _ hi, W.transportD_nmem _ hi]
    simp [ntr]

end GridMaps.WGrid

/-! ### One step -/

namespace WalkFamilies

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

set_option hygiene false in
local notation "TT'" => walkSeq S' n mw hmw' hC'

section One

variable {S : SeqDom} {n : ℕ} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}

/-- **The ends of a bond of the layer `n`** are the ends of the bond of `T^{(n)}` which gives it. -/
lemma key_ends (hn : n ≤ S.k) {b : Bd S n} {c : LBond (TT)} (e : key S n b = c.1) :
    (TT).ef (initialFine (TT) c) = levelPoint S n b.2 ∧
      (TT).ef (GridMaps.WGrid.bondEnd (TT) c) = levelPoint S n (b.2 + unit _ b.1) := by
  constructor
  · exact (ef_initialFine (TT) c).trans (congrArg (fun p => p.2.1) e).symm
  · rw [GridMaps.WGrid.ef_bondEnd, RetainedInteriorStraddling.levelPoint_step S hn, ← e]
    rfl

/-- **The bonds of `S_0`** are the bonds of `S` with both ends in `Z_0`. -/
lemma mem_ulpS₀ (hn : n ≤ S.k) (Sb : Set (Bd S n)) (Z : Finset (scaleGrid S n).Idx) (c : LBond (TT)) :
    c ∈ ulpS S mw hmw hC (S₀ S n Sb Z) ↔ c ∈ ulpS S mw hmw hC Sb ∧ initialFine (TT) c ∈ gfine S n Z ∧
      GridMaps.WGrid.bondEnd (TT) c ∈ gfine S n Z := by
  have key : ∀ b : Bd S n, key S n b = c.1 →
      ((initialFine (TT) c ∈ gfine S n Z ↔ levelPoint S n b.2 ∈ gset S n Z) ∧
        (GridMaps.WGrid.bondEnd (TT) c ∈ gfine S n Z ↔ levelPoint S n (b.2 + unit _ b.1) ∈ gset S n Z)) := fun b e => by
    obtain ⟨e1, e2⟩ := key_ends hn e
    constructor
    · show (TT).ef (initialFine (TT) c) ∈ gset S n Z ↔ _
      rw [e1]
      exact Iff.rfl
    · show (TT).ef (GridMaps.WGrid.bondEnd (TT) c) ∈ gset S n Z ↔ _
      rw [e2]
      exact Iff.rfl
  constructor
  · rintro ⟨b, hb, e⟩
    exact ⟨⟨b, hb.1, e⟩, (key b e).1.2 hb.2.1, (key b e).2.2 hb.2.2⟩
  · rintro ⟨⟨b, hb, e⟩, h1, h2⟩
    exact ⟨b, ⟨hb, (key b e).1.1 h1, (key b e).2.1 h2⟩, e⟩

/-- The bonds of `S ∖ S_0`. -/
lemma mem_ulpS₁ (hn : n ≤ S.k) (Sb : Set (Bd S n)) (Z : Finset (scaleGrid S n).Idx) (c : LBond (TT)) :
    c ∈ ulpS S mw hmw hC (Sb \ S₀ S n Sb Z) ↔ c ∈ ulpS S mw hmw hC Sb ∧ c ∉ ulpS S mw hmw hC (S₀ S n Sb Z) := by
  constructor
  · rintro ⟨b, hb, e⟩
    refine ⟨⟨b, hb.1, e⟩, ?_⟩
    rintro ⟨b', hb', e'⟩
    have h1 : b' = b := key_injective hn (e'.trans e.symm)
    exact hb.2 (h1 ▸ hb')
  · rintro ⟨⟨b, hb, e⟩, h1⟩
    exact ⟨b, ⟨hb, fun h2 => h1 ⟨b, h2, e⟩⟩, e⟩

/-- **The first ends of the bonds with a point of `Z_0`** lie in the interior of a set of cubes which contains `Z'_0`. -/
lemma gfine_inner (hj : n + 1 ≤ S.k) (hM : 6 ≤ (S.L : ℝ) ^ S.mM) {Z : Finset (scaleGrid S n).Idx}
    {P : Finset (scaleGrid S (n + 1)).Idx} (hZ : coarseSet S hj Z ⊆ P) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ gfine S n Z) : x ∈ innerOf (S.L ^ n) (gfine S (n + 1) P) := by
  intro w hw
  obtain ⟨C, hC'⟩ := cubesAt_nonempty (S := S) hj (S.ef (ofs x w))
  have h1 := (Finset.mem_filter.1 hC').2
  refine mem_iUnion₂.2 ⟨C, hZ ?_, h1⟩
  by_contra hCZ
  have h2 := gset_far S hj hCZ h1 hx
  have h3 : dist (S.ef (ofs x w)) (S.ef x) ≤ sp S.L S.k n := by
    rw [dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S)]
    have h4 : (Blocks.dinf (ofs x w) x : ℝ) ≤ ((S.L ^ n : ℕ) : ℝ) := by exact_mod_cast GridMaps.dinf_ofs_le x hw
    refine (mul_le_mul_of_nonneg_right h4 (eta_pos (k := S.k) S.Lpos).le).trans (le_of_eq ?_)
    unfold sp; push_cast; ring
  have h5 : gridSide S (S.L ^ S.mM) n = (S.L : ℝ) ^ S.mM * sp S.L S.k n := by
    show ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n = _
    push_cast; rfl
  have ha : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have h6 := mul_le_mul_of_nonneg_right hM ha.le
  rw [h5] at h2
  linarith only [h2, h3, h6, ha]

end One

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD} {Sb : Set (Bd S n)} {Z : Finset (scaleGrid S n).Idx}
  {P : Finset (scaleGrid S (n + 1)).Idx} {s : (scaleGrid S (n + 1)).Idx → ℂ} {Φ : Quad (TT) N} {κ : ℝ}

/-- The bonds of `S_0` have their first ends in the interior of `P`. -/
lemma u₀_inner (hZ : coarseSet S hj Z ⊆ P) {c : LBond (TT)} (hc : c ∈ A.u₀ Sb Z) :
    initialFine (TT) c ∈ innerOf (S.L ^ n) (gfine S (n + 1) P) :=
  gfine_inner hj A.side_ge hZ ((mem_ulpS₀ (Nat.le_of_succ_le hj) Sb Z c).1 hc).2.1

/-- **An operator with parameters vanishes at the functions which vanish on its walks.** -/
theorem gen_off {I : Type} {ω : I → RWalk A.hD F.RW} {b : I → ℝ}
    {K : I → Quad (TT) N → (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ)} {B δ : ℝ}
    {p : ℤ} (hK : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) B p δ ω b K)
    (hP : A.Par Z P s Φ κ) (hsum : Summable fun ι => A.cf Z s (ω ι) • K ι Φ) {X : Set (Site (SequenceAverages.N0 (TT)))}
    (hX : ∀ ω : RWalk A.hD F.RW, A.cf Z s ω ≠ 0 → ω.X ⊆ X) {f : LBond (TT) → Mat}
    (hf : ∀ c, initialFine (TT) c ∈ X → f c = 0) : (∑' ι, A.cf Z s (ω ι) • K ι Φ) f = 0 := by
  funext c
  rw [tsum_at hsum]
  refine (tsum_congr fun ι => ?_).trans tsum_zero
  by_cases h0 : A.cf Z s (ω ι) = 0
  · rw [h0, zero_smul]
  · have h1 : (dataKind (TT)).rest (enl (ω ι).last.1 ((ω ι).last.2 + 4)) f = 0 := by
      funext c'
      show (if initialFine (TT) c' ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4) then f c' else 0) = 0
      split_ifs with h
      · exact hf c' (hX _ h0 (enl4_sub_X (ω ι) (ω ι).last_mem h))
      · rfl
    rw [hK.reads_last ι Φ (hP.hΦ.mono (A.cf_sub Z hP.hW hP.hs0 _ h0)) f, h1, map_zero]
    exact smul_zero _

/-- `T(s)` vanishes at the functions which vanish on its walks. -/
theorem opT_off (hSb : Sb ⊆ bStarO S n) (hP : A.Par Z P s Φ κ) {X : Set (Site (SequenceAverages.N0 (TT)))}
    (hX : ∀ ω : RWalk A.hD F.RW, A.cf Z s ω ≠ 0 → ω.X ⊆ X) {f : LBond (TT) → Mat}
    (hf : ∀ c, initialFine (TT) c ∈ X → f c = 0) : A.opT Sb Z s Φ f = 0 := by
  obtain ⟨b, hb⟩ := A.famT hSb
  exact gen_off hb hP (A.summableT hP.hW hP.hs0 hP.hκ hP.hκM hP.hs hP.hΦ hSb) hX hf

/-- **The source `B(s)X` reads only the variables at the bonds on the walks.** -/
theorem Bs_off (hSb : Sb ⊆ bStarO S n) (hP : A.Par Z P s Φ κ) {X : Set (Site (SequenceAverages.N0 (TT)))}
    (hX : ∀ ω : RWalk A.hD F.RW, A.cf Z s ω ≠ 0 → ω.X ⊆ X) (i : Cix hG (A.u₀ Sb Z)) {k : Cix hG (A.uS Sb)}
    (hk : initialFine (TT) k.1.1 ∉ X) : A.Bs Sb Z s Φ i k = 0 := by
  have h1 : A.opT Sb Z s Φ (dl hG k.1.1 k.2) = 0 :=
    opT_off hSb hP hX fun c hc => ite_eq_right fun h' : c = k.1.1 => hk (h' ▸ hc)
  have h2 : prj hG (A.u₁ Sb Z) (0 : LBond (TT) → Mat) = 0 := by
    funext c
    unfold prj
    simp [ntr]
  rw [Bs_entry, h1, h2, map_zero]
  simp [ntr]

end ActStep

/-! ### Two steps -/

namespace ActGrid

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S S' : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {hj' : n + 1 ≤ S'.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hmw' : mw ≤ (oldSeq S' n).mM} {hC' : RetainedBaseCells (oldSeq S' n) mw} {γ CD CD' : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
  {A : ActStep hG rM F hj hmw hC ΩD γ CD} {ΩD' : Set (Tor (ellT S'.L S'.mT))} [Fact (S'.IsWide ΩD')] {A' : ActStep hG rM F hj' hmw' hC' ΩD' γ CD'}
  {P : Finset (scaleGrid S (n + 1)).Idx} (D : ActGrid A A' P)

/-- **Corresponding data of two activities**: the centres, the parameters, and the quadruples (`Corr`), the bounds of the
parameters, and the sets `S`, `S'` of bonds. -/
structure Full (Sb : Set (Bd S n)) (Sb' : Set (Bd S' n)) (Z : Finset (scaleGrid S n).Idx) (Z' : Finset (scaleGrid S' n).Idx)
    (s : (scaleGrid S (n + 1)).Idx → ℂ) (s' : (scaleGrid S' (n + 1)).Idx → ℂ) (Φ : Quad (TT) N) (Φ' : Quad (TT') N)
    (κ : ℝ) : Prop extends D.Corr Z Z' s s' Φ Φ' where
  hSb : Sb ⊆ bStarO S n
  hSb' : Sb' ⊆ bStarO S' n
  hcorr : D.W.inn.SbCorr Sb Sb'
  hκ : 0 ≤ κ
  hκM : 2 ^ 17 * κ ≤ F.δI * (S.L : ℝ) ^ S.mM
  hs : ∀ C, C ∉ coarseSet S hj Z → ‖s C‖ ≤ Real.exp κ
  hs' : ∀ C, C ∉ coarseSet S' hj' Z' → ‖s' C‖ ≤ Real.exp κ
  hZn : ∀ x ∈ gfine S (n + 1) P, (D.τ.map x ∈ gfine S' n Z' ↔ x ∈ gfine S n Z)

namespace Full

variable {D} {Sb : Set (Bd S n)} {Sb' : Set (Bd S' n)} {Z : Finset (scaleGrid S n).Idx} {Z' : Finset (scaleGrid S' n).Idx}
  {s : (scaleGrid S (n + 1)).Idx → ℂ} {s' : (scaleGrid S' (n + 1)).Idx → ℂ} {Φ : Quad (TT) N} {Φ' : Quad (TT') N} {κ : ℝ}
  (H : D.Full Sb Sb' Z Z' s s' Φ Φ' κ)

include H

lemma par : A.Par Z P s Φ κ := ⟨H.hZ, H.s0, H.hκ, H.hκM, H.hs, H.adm⟩

lemma par' : A'.Par Z' (P.image (D.φ (n + 1))) s' Φ' κ :=
  ⟨H.toCorr.hZP', H.s0', H.hκ, Corr.hκM' (D := D) H.hκM, H.hs', H.adm'⟩

/-- **The sets `S_0` correspond.** -/
lemma corr₀ : D.W.inn.SbCorr (S₀ S n Sb Z) (S₀ S' n Sb' Z') := fun c hc => by
  have hcX : initialFine (TT) c ∈ gfine S (n + 1) P := D.W.inner_sub hc
  have hend : GridMaps.WGrid.bondEnd (TT) c ∈ gfine S (n + 1) P := D.W.end_mem hc
  have e1 : initialFine (TT') (D.W.inn.lbMap c hc) = D.τ.map (initialFine (TT) c) := D.W.initialFine_lbMap c hcX
  have e2 : GridMaps.WGrid.bondEnd (TT') (D.W.inn.lbMap c hc) = D.τ.map (GridMaps.WGrid.bondEnd (TT) c) :=
    D.W.bondEnd_lbMap D.inRegion c hcX hend
  refine (mem_ulpS₀ (hmw := hmw) (hC := hC) (Nat.le_of_succ_le hj) Sb Z c).trans (Iff.trans ?_
    (mem_ulpS₀ (hmw := hmw') (hC := hC') (Nat.le_of_succ_le hj') Sb' Z' (D.W.inn.lbMap c hc)).symm)
  rw [e1, e2]
  exact and_congr (H.hcorr c hc) (and_congr (H.hZn _ hcX).symm (H.hZn _ hend).symm)

/-- The sets `S ∖ S_0` correspond. -/
lemma corr₁ : D.W.inn.SbCorr (Sb \ S₀ S n Sb Z) (Sb' \ S₀ S' n Sb' Z') := fun c hc =>
  (mem_ulpS₁ (hmw := hmw) (hC := hC) (Nat.le_of_succ_le hj) Sb Z c).trans
    ((and_congr (H.hcorr c hc) (not_congr (H.corr₀ c hc))).trans
      (mem_ulpS₁ (hmw := hmw') (hC := hC') (Nat.le_of_succ_le hj') Sb' Z' (D.W.inn.lbMap c hc)).symm)

lemma mem₀ (k : Cix hG (A.u₀ Sb Z)) : initialFine (TT) k.1.1 ∈ D.W.inn.X := u₀_inner (A := A) H.hZ k.1.2

lemma mem₀' (k : Cix hG (A'.u₀ Sb' Z')) : initialFine (TT') k.1.1 ∈ D.W.inn.τ.map '' D.W.inn.X := by
  have h1 := u₀_inner (A := A') H.toCorr.hZP' k.1.2
  rw [← D.image_gfine, D.hL] at h1
  exact D.W.image_inner.ge h1

/-- **The bijection of the coordinates on `S_0` and `S_0'`.** -/
def σ : Cix hG (A.u₀ Sb Z) ≃ Cix hG (A'.u₀ Sb' Z') :=
  ((Equiv.subtypeUnivEquiv H.mem₀).symm.trans (D.W.inn.cixE hG H.corr₀)).trans (Equiv.subtypeUnivEquiv H.mem₀')

lemma σ_bond (i : Cix hG (A.u₀ Sb Z)) : (H.σ i).1.1 = D.W.inn.lbMap i.1.1 (H.mem₀ i) := rfl

lemma σ_snd (i : Cix hG (A.u₀ Sb Z)) : (H.σ i).2 = i.2 := rfl

/-- The functions `e_{c,a}` at the bonds of `S_0`. -/
lemma dl_σ (i : Cix hG (A.u₀ Sb Z)) : dl hG (H.σ i).1.1 (H.σ i).2 = D.tr (dl hG i.1.1 i.2) :=
  (D.W.inn.transportD_dl hG i.1.1 (H.mem₀ i) i.2).symm

/-- The transport at the bonds of `S_0`. -/
lemma tr_σ (f : LBond (TT) → Mat) (i : Cix hG (A.u₀ Sb Z)) : D.tr f (H.σ i).1.1 = f i.1.1 :=
  D.W.inn.transportD_map f i.1.1 (H.mem₀ i)

/-- **The entries of `Q(s)` agree.** -/
theorem Qs_map (i j : Cix hG (A.u₀ Sb Z)) : A'.Qs Sb' Z' s' Φ' (H.σ i) (H.σ j) = A.Qs Sb Z s Φ i j := by
  have key : ∀ i j : Cix hG (A.u₀ Sb Z), A'.opΓ (S₀ S' n Sb' Z') Z' s' Φ' (dl hG (H.σ j).1.1 (H.σ j).2) (H.σ i).1.1 =
      A.opΓ (S₀ S n Sb Z) Z s Φ (dl hG j.1.1 j.2) i.1.1 := fun i j => by
    rw [H.dl_σ, H.toCorr.opΓ_map ((S₀_sub Sb Z).trans H.hSb) ((S₀_sub Sb' Z').trans H.hSb') H.corr₀ H.hκ H.hκM H.hs H.hs',
      H.tr_σ]
  rw [Qs_entry, Qs_entry, key i j, key j i, H.σ_snd, H.σ_snd]

/-- **The entries of `B(s)` agree** at the variables with the first ends in the interior of `P`. -/
theorem Bs_map (i : Cix hG (A.u₀ Sb Z)) (k : {k : Cix hG (A.uS Sb) // initialFine (TT) k.1.1 ∈ D.W.inn.X}) :
    A'.Bs Sb' Z' s' Φ' (H.σ i) (D.W.inn.cixE hG H.hcorr k).1 = A.Bs Sb Z s Φ i k.1 := by
  have h1 : dl hG (D.W.inn.cixE hG H.hcorr k).1.1.1 (D.W.inn.cixE hG H.hcorr k).1.2 = D.tr (dl hG k.1.1.1 k.1.2) :=
    (D.W.inn.transportD_dl hG k.1.1.1 k.2 k.1.2).symm
  have h2 : ∀ g : LBond (TT) → Mat, prj hG (A'.u₁ Sb' Z') (D.tr g) = D.tr (prj hG (A.u₁ Sb Z) g) := fun g =>
    (D.W.inn.transportD_prj hG H.corr₁ g).symm
  have h3 := (congrArg (A'.opT Sb' Z' s' Φ') h1).trans
    (H.toCorr.opT_map H.hSb H.hSb' H.hcorr H.hκ H.hκM H.hs H.hs' (dl hG k.1.1.1 k.1.2))
  have h4 := (congrArg (prj hG (A'.u₁ Sb' Z')) h3).trans (h2 _)
  have h5 := (congrArg (A'.opΓ Sb' Z' s' Φ') h4).trans (H.toCorr.opΓ_map H.hSb H.hSb' H.hcorr H.hκ H.hκM H.hs H.hs' _)
  exact (Bs_entry (A := A') _ _ _ _ _ _).trans ((congrArg₂ (fun e f => ntr (eb hG e * f)) (H.σ_snd i)
    ((congrFun h5 _).trans (H.tr_σ _ i))).trans (Bs_entry (A := A) _ _ _ _ _ _).symm)

/-- **The integral `f(s)` of an activity is carried by the grid map** (`prop:activity-locality`): for corresponding data and
integrands which agree at the fields with corresponding coordinates. -/
theorem fI_map {𝔸 : Type*} [NormedAddCommGroup 𝔸] [NormedSpace ℂ 𝔸] {r : Cix hG (A.u₀ Sb Z) → ℂ}
    {r' : Cix hG (A'.u₀ Sb' Z') → ℂ} (hr : ∀ i, r' (H.σ i) = r i) {Ψ : Fd N S n → 𝔸} {Ψ' : Fd N S' n → 𝔸}
    (hΨ : ∀ x : Cix hG (A.u₀ Sb Z) → ℝ, Ψ' (A'.fld Sb' Z' fun i => x (H.σ.symm i)) = Ψ (A.fld Sb Z x)) :
    A'.fI Sb' Z' s' Φ' r' Ψ' = A.fI Sb Z s Φ r Ψ := by
  have h := condI_gam_marg H.σ (D.W.inn.cixE hG H.hcorr) H.Qs_map H.Bs_map
    (fun i k hk => Bs_off H.hSb H.par (fun ω hω => H.toCorr.sub hω) i hk)
    (fun i k hk => Bs_off H.hSb' H.par' (fun ω hω => H.toCorr.sub' hω) i hk) hr fun x => Ψ' (A'.fld Sb' Z' x)
  unfold ActStep.fI
  refine h.trans ?_
  simp only [hΨ]
  rfl

/-- **The fields with corresponding coordinates agree at corresponding bonds.** -/
theorem fld_map (x : Cix hG (A.u₀ Sb Z) → ℝ) {b : Bd S n} {b' : Bd S' n} {c : LBond (TT)} (hc : initialFine (TT) c ∈ D.W.inn.X)
    (hb : key S n b = c.1) (hb' : key S' n b' = (D.W.inn.lbMap c hc).1) :
    A'.fld Sb' Z' (fun i => x (H.σ.symm i)) b'.1 b'.2 = A.fld Sb Z x b.1 b.2 := by
  rw [A.fld_of_eq x hb, A'.fld_of_eq _ hb']
  by_cases h : c ∈ A.u₀ Sb Z
  · have h' : D.W.inn.lbMap c hc ∈ A'.u₀ Sb' Z' := (H.corr₀ c hc).1 h
    rw [cvec_of_mem hG _ ⟨c, h⟩, cvec_of_mem hG _ ⟨_, h'⟩]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : H.σ.symm (⟨D.W.inn.lbMap c hc, h'⟩, a) = (⟨c, h⟩, a) := (Equiv.symm_apply_eq _).2 rfl
    exact congrArg (fun t => ((x t : ℝ) : ℂ) • eb hG a) e
  · have h' : D.W.inn.lbMap c hc ∉ A'.u₀ Sb' Z' := fun h' => h ((H.corr₀ c hc).2 h')
    rw [cvec_of_notMem hG _ h, cvec_of_notMem hG _ h']

end Full

end ActGrid

end WalkFamilies
end CoreLean
