/-
`thm:propagators`(iii) for the operators of `1`-forms with the smallness of the averaged configurations required
only where the averages are read.

* `moveC_val_box`, `hol_box`, `relLog_box`: the relative average `𝓜_𝐔(A)(c)` depends on `A` only at the bonds of the
  box of `c` (`BoxBond`), since all its paths run through these bonds (`StraightExtension.paths_in`);
* `Qlin_box`: hence so does its linear part `Q(𝐔)` (the derivative along `t ↦ tA` at `0`);
* `QGood1`, `Qcomp_gauge_at1`: the covariance of `Q_j` at a bond under the cone condition (`GoodAt`, `LoopsGood` at
  the centres of the relative averages below it).
-/
import CoreLean.SFCovarianceLoc

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RelativeAverage

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo StraightExtension AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n]

/-- Two `1`-forms which agree on the bonds of the box of `c` give the same values of `𝐔_B` on the bonds with both
ends in `B(c₋) ∪ B(c₊)`. -/
lemma moveC_val_box (V : Config N n) {B B' : Fin 4 → Site n → Mat} {y : Site n} {h : ℕ} {μ : Fin 4}
    (hBB : ∀ ρ z, BoxBond y h μ ρ z → B ρ z = B' ρ z) (t : Bond n)
    (hs : Bm y h t.site ∨ Bp y h μ t.site) (hp : Bm y h t.plus ∨ Bp y h μ t.plus) :
    (moveC V B).val t = (moveC V B').val t := by
  obtain ⟨z, ρ, s⟩ := t
  cases s
  · have hp' : Bm y h (z - unit n ρ) ∨ Bp y h μ (z - unit n ρ) := by simpa [Bond.plus] using hp
    have hb : BoxBond y h μ ρ (z - unit n ρ) := ⟨hp', by rw [sub_add_cancel]; exact hs⟩
    simp [Config.val, moveC, hBB ρ _ hb]
  · have hp' : Bm y h (z + unit n ρ) ∨ Bp y h μ (z + unit n ρ) := by simpa [Bond.plus] using hp
    have hb : BoxBond y h μ ρ z := ⟨hs, hp'⟩
    simp [Config.val, moveC, hBB ρ _ hb]

lemma hol_box (V : Config N n) {B B' : Fin 4 → Site n → Mat} {y : Site n} {h : ℕ} {μ : Fin 4}
    (hBB : ∀ ρ z, BoxBond y h μ ρ z → B ρ z = B' ρ z) (γ : List (Bond n))
    (hγ : ∀ t ∈ γ, (Bm y h t.site ∨ Bp y h μ t.site) ∧ (Bm y h t.plus ∨ Bp y h μ t.plus)) :
    (moveC V B).hol γ = (moveC V B').hol γ :=
  hol_congr_of γ fun t ht => moveC_val_box V hBB t (hγ t ht).1 (hγ t ht).2

/-- **The relative average depends only on the bonds of the box**. -/
theorem relLog_box' (V : Config N n) {B B' : Fin 4 → Site n → Mat} {y : Site n} {h : ℕ} {μ : Fin 4}
    (hn : 4 * h + 2 ≤ n) (hBB : ∀ ρ z, BoxBond y h μ ρ z → B ρ z = B' ρ z) :
    relLog V B y μ h = relLog V B' y μ h := by
  have hnd : ∀ x Γ, (ordG h x Γ).Nodup := fun x Γ => (ordG_perm h x Γ).nodup_iff.2 (by decide)
  have e1 : ∀ x Γ, (moveC V B).hol (stair y (offP h x) (ordG h x Γ) 0) =
      (moveC V B').hol (stair y (offP h x) (ordG h x Γ) 0) :=
    fun x Γ => hol_box V hBB _ (paths_in hn μ (offP_inM h x) _ (hnd x Γ)).1
  have e2 : ∀ x, (moveC V B).hol (segZ μ (ofs y (offP h x)) ((2 * h + 1 : ℕ) : ℤ)) =
      (moveC V B').hol (segZ μ (ofs y (offP h x)) ((2 * h + 1 : ℕ) : ℤ)) :=
    fun x => hol_box V hBB _ (paths_in hn μ (offP_inM h x) [] List.nodup_nil).2.2
  have e3 : ∀ x Γ', (moveC V B).hol (stair (ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ) : Fin 4 → ℤ)) (offP h x)
      (ordG h x Γ') 0) = (moveC V B').hol (stair (ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ) : Fin 4 → ℤ))
      (offP h x) (ordG h x Γ') 0) :=
    fun x Γ' => hol_box V hBB _ (paths_in hn μ (offP_inM h x) _ (hnd x Γ')).2.1
  have e4 : (moveC V B).hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) = (moveC V B').hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) := by
    have := (paths_in (y := y) hn μ (inM_zero h) [] List.nodup_nil).2.2
    rw [ofs_zero] at this
    exact hol_box V hBB _ this
  have hG : ∀ x Γ, holG (moveC V B) y h x Γ = holG (moveC V B') y h x Γ := fun x Γ => e1 x Γ
  have hGp : ∀ x Γ, holG (moveC V B) (cPlus y μ h) h x Γ = holG (moveC V B') (cPlus y μ h) h x Γ :=
    fun x Γ => e3 x Γ
  have hE : ∀ x, expsG (moveC V B) y h x = expsG (moveC V B') y h x := fun x => by
    funext i; unfold expsG; simp only [hG]
  have hEp : ∀ x, expsG (moveC V B) (cPlus y μ h) h x = expsG (moveC V B') (cPlus y μ h) h x := fun x => by
    funext i; unfold expsG; simp only [hGp]
  have hT : ∀ x, trans (moveC V B) y h x = trans (moveC V B') y h x := fun x => by
    simp only [trans, hE, hG]
  have hTp : ∀ x, trans (moveC V B) (cPlus y μ h) h x = trans (moveC V B') (cPlus y μ h) h x := fun x => by
    simp only [trans, hEp, hGp]
  have hS : siteFactor V B y h = siteFactor V B' y h := by simp only [siteFactor, hT]
  have hSp : siteFactor V B (cPlus y μ h) h = siteFactor V B' (cPlus y μ h) h := by simp only [siteFactor, hTp]
  have hA : avgM (moveC V B) y μ h = avgM (moveC V B') y μ h := by
    simp only [avgM, avgLogU, betaLog, ← loop_eq_hol, e1, e2, e3, e4]
  simp only [relLog, relAvg, hS, hSp, hA]

/-- **The linear part depends only on the bonds of the box**. -/
theorem Qlin_box' (V : Config N n) {B B' : Fin 4 → Site n → Mat} {y : Site n} {h : ℕ} {μ : Fin 4}
    (hn : 4 * h + 2 ≤ n) (hBB : ∀ ρ z, BoxBond y h μ ρ z → B ρ z = B' ρ z) :
    Qlin V y μ h B = Qlin V y μ h B' := by
  set F : (Fin 4 → Site n → Mat) → Mat := fun C => relLog V C y μ h
  have hline : ∀ C C' : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → C ρ z = C' ρ z) →
      (fun t : ℂ => F (t • C)) = fun t : ℂ => F (t • C') := fun C C' hC => by
    funext t
    exact relLog_box' V hn fun ρ z hb => by simp only [Pi.smul_apply, hC ρ z hb]
  simp only [Qlin, ContinuousLinearMap.smul_apply]
  congr 1
  by_cases hd : DifferentiableAt ℂ F 0
  · have hl : ∀ C : Fin 4 → Site n → Mat, HasDerivAt (fun t : ℂ => F (t • C)) (fderiv ℂ F 0 C) 0 := fun C => by
      have h1 : HasDerivAt (fun t : ℂ => t • C) C 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const C
      have h2 : HasFDerivAt F (fderiv ℂ F 0) ((fun t : ℂ => t • C) 0) := by
        simp only [zero_smul]; exact hd.hasFDerivAt
      exact h2.comp_hasDerivAt (0 : ℂ) h1
    have h1 := hl B
    rw [hline B B' hBB] at h1
    exact h1.unique (hl B')
  · simp only [F] at hd
    rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

end RelativeAverage

namespace SFCov

open MultiscaleAverages AverageHolo RelativeAverage LatticePaths RegularAverages BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The cone condition for `1`-forms**: `GoodAt` at both ends and `LoopsGood` at the centre of each relative average
below the bond `(y, κ)` (`y` at the level `j`), the averages below reaching the bonds of its box. -/
def QGood1 (h m k : ℕ) (U : Config N (nn h m k 0)) : (j : ℕ) → Fin 4 → Site (nn h m k j) → Prop
  | 0, _, _ => True
  | j + 1, κ, y => GoodAt (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (up h m k j y) h ∧
      GoodAt (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (cPlus (up h m k j y) κ h) h ∧
      LoopsGood (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (up h m k j y) κ h ∧
      ∀ ρ z, BoxBond (up h m k j y) h κ ρ z → QGood1 h m k U j ρ z

set_option maxHeartbeats 1600000 in
/-- **The covariance of `Q_j` at a bond**: `Q_j(U^u)Ad_uA(κ, y) = Ad_{u(L^jy)}Q_j(U)A(κ, y)` under the cone condition
at `(y, κ)`. -/
theorem Qcomp_gauge_at1_active (h m k : ℕ) (hn : ∀ l, l < k → 4 * h + 4 ≤ nn h m k l) (U : Config N (nn h m k 0))
    (u : Site (nn h m k 0) → GLN) (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖) (A : Form1 N (nn h m k 0)) :
    ∀ j, j ≤ k → ∀ κ y, QGood1 h m k U j κ y →
      MultiscaleAverages.Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) j (AdF1 u A) κ y =
        Ad (u (ups h m k j y)) (MultiscaleAverages.Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j A κ y) := by
  intro j
  induction j with
  | zero => intro _ κ y _; rfl
  | succ j ih =>
      intro hj κ y hgood
      obtain ⟨hg, hg', hl, hrest⟩ := hgood
      rw [MultiscaleAverages.Qcomp_succ, MultiscaleAverages.Qcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply,
        MultiscaleAverages.Qstep_apply, MultiscaleAverages.Qstep_apply, Mpow_gauge h m k U u j (by omega)]
      have hloc : Qlin ((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j).gauge (u ∘ ups h m k j))
          (up h m k j y) κ h
            (MultiscaleAverages.Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) j (AdF1 u A)) =
          Qlin ((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j).gauge (u ∘ ups h m k j))
            (up h m k j y) κ h
              (AdF (u ∘ ups h m k j) (MultiscaleAverages.Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j A)) :=
        Qlin_box' _ (by have := hn j (by omega); omega) fun ρ z hb => by
          rw [ih (by omega) ρ z (hrest ρ z hb)]; rfl
      rw [hloc]
      exact Qlin_gauge (u ∘ ups h m k j) hg hg' hl (fun X => hu _ X) (fun X => hu _ X) _

/-- Version with a bound on the whole sequence of levels. -/
theorem Qcomp_gauge_at1 (h m k : ℕ) (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (U : Config N (nn h m k 0))
    (u : Site (nn h m k 0) → GLN) (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖) (A : Form1 N (nn h m k 0)) :
    ∀ j, j ≤ k → ∀ κ y, QGood1 h m k U j κ y →
      MultiscaleAverages.Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) j (AdF1 u A) κ y =
        Ad (u (ups h m k j y)) (MultiscaleAverages.Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j A κ y) := by
  exact Qcomp_gauge_at1_active h m k (fun l _ => hn l) U u hu A

variable (S : Lattices.SeqDom)

/-- **The covariance of `Q` under the cone condition at the layer bonds**. -/
theorem Qseq_gauge_loc_active (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hn : ∀ l, l < S.k → 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    (hg : ∀ c : SequenceIndex.LBond S, QGood1 (SequenceAverages.hS S) S.mT S.k U c.1.1 c.1.2.2
      (SequenceAverages.crd S c.1.1 c.1.2.1))
    (A : Form1 N (SequenceAverages.N0 S)) (c : SequenceIndex.LBond S) :
    SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (AdF1 u A) c =
      Ad (uC S u c) (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A c) := by
  rw [SequenceAverages.Qseq_apply, SequenceAverages.Qseq_apply,
    Qcomp_gauge_at1_active (SequenceAverages.hS S) S.mT S.k hn U u hu A c.1.1 c.2.1 _ _ (hg c)]
  rfl

/-- Version with a bound on the whole sequence of levels. -/
theorem Qseq_gauge_loc (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    (hg : ∀ c : SequenceIndex.LBond S, QGood1 (SequenceAverages.hS S) S.mT S.k U c.1.1 c.1.2.2
      (SequenceAverages.crd S c.1.1 c.1.2.1))
    (A : Form1 N (SequenceAverages.N0 S)) (c : SequenceIndex.LBond S) :
    SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (AdF1 u A) c =
      Ad (uC S u c) (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A c) := by
  exact Qseq_gauge_loc_active S U u hu (fun l _ => hn l) hg A c

/-- **The covariance of `Q^*`** on `1`-forms. -/
theorem QseqStar_gauge_loc (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    (hg : ∀ c : SequenceIndex.LBond S, QGood1 (SequenceAverages.hS S) S.mT S.k U c.1.1 c.1.2.2
      (SequenceAverages.crd S c.1.1 c.1.2.1))
    (μ : SequenceIndex.LBond S → Mat) :
    SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)
        (fun c => Ad (uC S u c) (μ c)) =
      AdF1 u (SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U μ) := by
  have hnd := ConcretePairing.pairForm1_nondegenerate (N := N) (n := SequenceAverages.N0 S)
    (SequenceAverages.a0_pos S)
  rw [← sub_eq_zero]
  refine hnd.1 _ fun A => ?_
  set A0 : Form1 N (SequenceAverages.N0 S) := fun ν x => Ad (u x)⁻¹ (A ν x)
  have hA : A = AdF1 u A0 := by
    funext ν x; simp only [AdF1, A0]; rw [← Ad_mul, mul_inv_cancel, Ad_one]
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, SequenceAverages.QseqStar_spec, hA]
  have hQ : SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (AdF1 u A0) =
      fun c => Ad (uC S u c) (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A0 c) :=
    funext fun c => Qseq_gauge_loc S U u hu hn hg A0 c
  rw [hQ]
  simp only [SequenceIndex.pairLB, CriticalConcrete.pairF]
  rw [wpair_Ad, ← CriticalConcrete.pairF, ← SequenceIndex.pairLB, ← SequenceAverages.QseqStar_spec]
  simp only [ConcretePairing.pairForm1_apply']
  refine Finset.sum_congr rfl fun ν _ => ?_
  exact (wpair_Ad _ (fun x => u x) _ _).symm




/-- **The covariance of the constraint operator** `Q^*𝖺Q` on `1`-forms. -/
theorem constraintOp_gauge_loc (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    (hg : ∀ c : SequenceIndex.LBond S, QGood1 (SequenceAverages.hS S) S.mT S.k U c.1.1 c.1.2.2
      (SequenceAverages.crd S c.1.1 c.1.2.1))
    (aa : ℂ) (A : Form1 N (SequenceAverages.N0 S)) :
    SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa (AdF1 u A) =
      AdF1 u (SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa A) := by
  simp only [SequenceAverages.constraintOp, LinearMap.comp_apply]
  have hQ : SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (AdF1 u A) =
      fun c => Ad (uC S u c) (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A c) :=
    funext fun c => Qseq_gauge_loc S U u hu hn hg A c
  rw [hQ]
  have hW : ∀ (w : SequenceIndex.LBond S → ℂ) (q : SequenceIndex.LBond S → Mat),
      ConcretePairing.mulW w (fun c => Ad (uC S u c) (q c)) = fun c => Ad (uC S u c) (ConcretePairing.mulW w q c) :=
    fun w q => by funext c; simp only [ConcretePairing.mulW, LinearMap.coe_mk, AddHom.coe_mk, Ad_smul]
  rw [hW, QseqStar_gauge_loc S U u hu hn hg]


/-- **The covariance of `Δ_𝖺 = Δ(U) + DRD^* + Q^*𝖺Q`**. -/
theorem DeltaA_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    (hg : ∀ c : SequenceIndex.LBond S, QGood1 (SequenceAverages.hS S) S.mT S.k U c.1.1 c.1.2.2
      (SequenceAverages.crd S c.1.1 c.1.2.1))
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    SequenceOperators.DeltaA S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD ha * AdL1 S u =
      AdL1 S u * SequenceOperators.DeltaA S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD ha := by
  refine LinearMap.ext fun A => ?_
  simp only [Module.End.mul_apply, SequenceOperators.DeltaA, LinearMap.add_apply, LinearMap.comp_apply, AdL1_apply]
  rw [constraintOp_gauge_loc S U u hu hn hg (aa : ℂ) A]
  have h1 : hessLin (((SequenceAverages.a0 S : ℝ) : ℂ)) hG ha (U.gauge u) (AdF1 u A) =
      AdF1 u (hessLin (((SequenceAverages.a0 S : ℝ) : ℂ)) hG ha U A) :=
    hessOp_gauge _ hG ha A U u huG
  rw [h1, SequenceOperators.Ds1L_apply, Ds1_gauge]
  have h2 := Rs_gauge_loc S hG U u huG hu hY aa ΩD (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A)
  rw [show (AdF0 u (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A)) =
      fun z => Ad (u z) (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A z) from rfl, h2,
    SequenceOperators.D0L_apply,
    show (fun x => Ad (u x) (SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD
      (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A) x)) = AdF0 u (SequenceOperators.Rs S hG (fun _ => True)
        (fun W => LogM (W : Mat)) U aa ΩD (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A)) from rfl, D0_gauge,
    SequenceOperators.D0L_apply, SequenceOperators.Ds1L_apply]
  funext μ x
  simp only [AdF1, Pi.add_apply, Ad_add]


/-- **`thm:propagators`(iii) for `G`**: `G(U^u)Ad_u = Ad_uG(U)` for `u` with values in `G^c`, bounded on `Ad`,
when the averaged configurations of `U` satisfy `GoodAt` and `LoopsGood` at every level. -/
theorem Gs_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    (hg : ∀ c : SequenceIndex.LBond S, QGood1 (SequenceAverages.hS S) S.mT S.k U c.1.1 c.1.2.2
      (SequenceAverages.crd S c.1.1 c.1.2.1))
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (A : Form1 N (SequenceAverages.N0 S)) :
    SequenceOperators.Gs S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD ha (AdF1 u A) =
      AdF1 u (SequenceOperators.Gs S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD ha A) := by
  have hPA : SequenceOperators.piF1 hG ΩD * AdL1 S u = AdL1 S u * SequenceOperators.piF1 hG ΩD := by
    refine LinearMap.ext fun (B : Form1 N (SequenceAverages.N0 S)) => ?_
    funext μ x
    simp only [Module.End.mul_apply, AdL1_apply, AdF1, SequenceOperators.piF1, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hx : x ∈ SequenceOperators.bondsOf ΩD μ
    · simp only [Set.indicator_of_mem hx, proj_Ad hG (huG x)]
    · simp only [Set.indicator_of_notMem hx]
      have : Ad (u x) (0 : Mat) = 0 := by simpa using Ad_smul (u x) (0 : ℂ) (0 : Mat)
      rw [this]
  exact cinv_conj (SequenceOperators.piF1 hG ΩD) _ _ (AdL1 S u) (AdL1 S (fun x => (u x)⁻¹)) (AdL1_mul_inv S u)
    (AdL1_inv_mul S u) hPA (DeltaA_gauge_loc S hG U u huG hu hn hg hY aa ΩD ha) A



end SFCov
end CoreLean

end
