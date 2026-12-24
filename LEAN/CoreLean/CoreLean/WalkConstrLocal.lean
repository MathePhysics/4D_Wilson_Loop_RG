/-
The locality of the averages of `1`-forms in the form (BALABAN_CORE.tex, `eq:first-remainder`: "at a bond of the support
of `h_□` the value of `A_sv` depends on `v` … within the distance `2La_j` of the bond"), on the fine model, at every
configuration:
* `Qcomp_congrB`: `Q_j(U)B` at a bond depends on `B` only on the bonds of its cone (`ConeB`), by `Qlin_restrict` at
  each level, as `Qcomp_local` for the configuration;
* `coneB_Xc`: the cone of a positive bond `(j, y, μ)` of the layers lies in the bonds of the box `Xc S j y μ`
  (the induction of `coneB_QB` with `region_Xc` at the bottom);
* `Qat_congrB`: hence `Q_at B (j, y, μ)` depends on `B` only on the bonds `Bq S j y μ`.

* `Qcomp_congrB`, `coneB_Xc`, `Qat_congrB`.
-/
module

public import CoreLean.SFLocalityGeom
public import CoreLean.SFConstraintBound

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFLocality

open Lattices MultiscaleAverages RelativeAverage LocalLevels

attribute [local instance] Classical.propDecidable

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {h m k : ℕ}

/-- **The averages of `1`-forms are local in the form**: `Q_j(U)B` at a bond depends on `B` only on its cone. -/
theorem Qcomp_congrB_small_dims (hn : ∀ l, 4 * h + 2 ≤ nn h m k l) (U : Config N (nn h m k 0)) (B B' : Form1 N (nn h m k 0)) :
    ∀ j κ y, ConeB h m k (fun μ z => B μ z = B' μ z) j κ y →
      Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j B κ y =
        Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j B' κ y
  | 0, _, _, hy => hy
  | j + 1, κ, y, hy => by
      have h42 : 4 * h + 2 ≤ nn h m k j := hn j
      set y' := up h m k j y
      set V := Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j
      have e1 : Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U (j + 1) B κ y =
          Qlin V y' κ h (restrictF (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j B) (InBoxB y' h κ)) :=
        Qlin_restrict h42 V _ y' κ
      have e2 : Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U (j + 1) B' κ y =
          Qlin V y' κ h (restrictF (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j B') (InBoxB y' h κ)) :=
        Qlin_restrict h42 V _ y' κ
      have hr : restrictF (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j B) (InBoxB y' h κ) =
          restrictF (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j B') (InBoxB y' h κ) := by
        funext ν z
        simp only [restrictF]
        split_ifs with hz
        · exact Qcomp_congrB_small_dims hn U B B' j ν z (hy ν z hz)
        · rfl
      rw [e1, e2, hr]

/-- Version with the stronger dimension hypothesis. -/
theorem Qcomp_congrB (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (U : Config N (nn h m k 0)) (B B' : Form1 N (nn h m k 0)) :
    ∀ j κ y, ConeB h m k (fun μ z => B μ z = B' μ z) j κ y →
      Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j B κ y =
        Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j B' κ y := by
  exact Qcomp_congrB_small_dims (fun l => le_trans (by omega) (hn l)) U B B'

end SFLocality

namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal
  MultiscaleAverages AverageHolo RelativeAverage LatticePaths
  RegularAverages BlockPaths AxialStraightLattice AxialReference SFLocality

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "NF" => SequenceAverages.N0 S
/-- **The cone of a positive bond of a layer lies in its box.** -/
theorem coneB_Xc_active (hn : ∀ l, l < S.k → 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    {P : Fin 4 → Site NF → Prop} {j : ℕ} {y : Site NF} {μ : Fin 4} (hq : (j, y, μ) ∈ QB S)
    (hP : ∀ ν z, z ∈ Xc S j y μ → z + unit NF ν ∈ Xc S j y μ → P ν z) :
    ConeB (SequenceAverages.hS S) S.mT S.k P j μ (SequenceAverages.crd S j (S.ef y)) := by
  classical
  have hq' := hq
  simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and] at hq'
  obtain ⟨hjk1, hlat, -⟩ := hq'
  have hjk : j ≤ S.k := Nat.lt_succ_iff.1 hjk1.1
  set h := SequenceAverages.hS S with hhd
  rw [crd_ef S hjk hlat]
  set c0 := c0Of S hlat
  set base : ∀ l, Site (nn h S.mT S.k l) := LevelsBridge.baseOf h S.mT S.k c0 j
  have himg : ∀ l x' (w : Site (nn h S.mT S.k l)), BoxGeometry.Lat (Lz h) l x' →
      w = img h (base l) l (x' + Lz h ^ l • rep (img h (base l) l x') h w) := fun l x' w hx' => by
    rw [← img_add (base l) hx', StraightExtension.ofs_rep]
  have hlatv : ∀ l x' (v : Fin 4 → ℤ), BoxGeometry.Lat (Lz h) l x' → BoxGeometry.Lat (Lz h) l (x' + Lz h ^ l • v) :=
    fun l x' v hx' σ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (hx' σ).add (dvd_mul_right _ _)
  have hsucc : ∀ l, l < S.k → ∀ x' (w : Site (nn h S.mT S.k l)) (κ ν : Fin 4),
      (Bm (img h (base l) l x') h w ∨ Bp (img h (base l) l x') h κ w) →
      x' + Lz h ^ l • rep (img h (base l) l x') h w + Lz h ^ l • Pi.single ν 1 =
        x' + Lz h ^ l • rep (img h (base l) l x') h (w + unit _ ν) := fun l hl x' w κ ν hw => by
    rw [StraightExtension.rep_succ (hn l hl) hw ν, smul_add, add_assoc]
  have key : ∀ l, l ≤ j → ∀ κ x', BoxGeometry.Lat (Lz h) l x' → Rg h j μ l x' →
      Rg h j μ l (x' + Lz h ^ l • Pi.single κ 1) → ConeB h S.mT S.k P l κ (img h (base l) l x') := by
    intro l
    induction l with
    | zero =>
        intro _ κ x' _ h1 h2
        show P κ (img h (base 0) 0 x')
        rw [show base 0 = y from baseOf_zero S hlat, img_zero]
        refine hP κ _ (region_Xc S hq x' h1) ?_
        rw [← cast_add_single]
        exact region_Xc S hq _ h2
    | succ l ih =>
        intro hl κ x' hx' h1 h2
        have hlk : l < S.k := lt_of_lt_of_le (by omega) hjk
        have hup := LevelsBridge.up_img h S.mT S.k base l hlk
          (LevelsBridge.base_up h S.mT S.k c0 j l (by omega) hlk) x' hx'
        have hx'l : BoxGeometry.Lat (Lz h) l x' := fun σ =>
          (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx' σ)
        intro ρ z hb
        rw [hup] at hb
        rw [himg l x' z hx'l]
        refine ih (by omega) ρ _ (hlatv l x' _ hx'l) (rg_box h1 h2 hb.1) ?_
        rw [hsucc l hlk x' z κ ρ hb.1]
        exact rg_box h1 h2 hb.2
  have h0 := key j le_rfl μ 0 (fun σ => dvd_zero _) (fun σ => by
      have : (0 : ℤ) ≤ if σ = μ ∨ σ = μ then Lz h ^ j else 0 := by
        split_ifs <;> [exact pow_nonneg (by unfold Lz; omega) _; exact le_rfl]
      simp only [Hw, sub_self, Int.zero_ediv, neg_zero, Pi.zero_apply]; exact ⟨le_rfl, by linarith⟩)
    (fun σ => by
      simp only [Hw, sub_self, Int.zero_ediv, neg_zero, add_zero, zero_add, Pi.smul_apply, smul_eq_mul]
      by_cases hσ : σ = μ
      · subst hσ; simp; exact pow_nonneg (by unfold Lz; omega) _
      · simp [Pi.single_apply, hσ])
  have hi0 : img h (base j) j 0 = base j := by
    funext σ; simp [img, qt, ofs]
  rw [hi0] at h0
  exact h0

/-- Version with a bound on the whole sequence of levels. -/
theorem coneB_Xc (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    {P : Fin 4 → Site NF → Prop} {j : ℕ} {y : Site NF} {μ : Fin 4} (hq : (j, y, μ) ∈ QB S)
    (hP : ∀ ν z, z ∈ Xc S j y μ → z + unit NF ν ∈ Xc S j y μ → P ν z) :
    ConeB (SequenceAverages.hS S) S.mT S.k P j μ (SequenceAverages.crd S j (S.ef y)) := by
  exact coneB_Xc_active S (fun l _ => hn l) hq hP

/-- **`Q_at` depends on the form only on the bonds of the box.** -/
theorem Qat_congrB_active [NeZero N]
    (hn : ∀ l, l < S.k → 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l) (U : Config N NF)
    (B B' : Fin 4 → Site NF → Mat) {q : ℕ × Site NF × Fin 4} (hq : q ∈ QB S)
    (hBB : ∀ b ∈ Bq S q.1 q.2.1 q.2.2, B b.2 b.1 = B' b.2 b.1) : Qat S U B q = Qat S U B' q := by
  obtain ⟨j, y, μ⟩ := q
  have hq' := hq
  simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and] at hq'
  obtain ⟨hjk1, hlat, -⟩ := hq'
  have hjk : j ≤ S.k := by omega
  rw [Qat_eq S U B hlat, Qat_eq S U B' hlat, ← crd_ef S hjk hlat]
  have hn₂ (l : ℕ) : 4 * SequenceAverages.hS S + 2 ≤ nn (SequenceAverages.hS S) S.mT S.k l := by
    unfold nn
    have hpow := Nat.le_self_pow (show S.mT + (S.k - l) ≠ 0 by have := S.one_le_mT; omega)
      (2 * SequenceAverages.hS S + 1)
    omega
  refine Qcomp_congrB_small_dims hn₂ U B B' j μ _ (coneB_Xc_active S hn hq fun ν z h1 h2 => ?_)
  exact hBB (z, ν) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)

/-- Version with a bound on the whole sequence of levels. -/
theorem Qat_congrB [NeZero N]
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l) (U : Config N NF)
    (B B' : Fin 4 → Site NF → Mat) {q : ℕ × Site NF × Fin 4} (hq : q ∈ QB S)
    (hBB : ∀ b ∈ Bq S q.1 q.2.1 q.2.2, B b.2 b.1 = B' b.2 b.1) : Qat S U B q = Qat S U B' q := by
  exact Qat_congrB_active S (fun l _ => hn l) U B B' hq hBB

end SFBounds
end CoreLean

end
