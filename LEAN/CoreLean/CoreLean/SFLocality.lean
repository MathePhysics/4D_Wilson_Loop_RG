/-
The locality of the averaged configurations and of the averages in the configuration (BALABAN_CORE.tex,
`lem:average`(ii) along the levels, `prop:relative-average-order`): the level `M^j(U)` at a bond, the average
`Q_j(U)B` at a bond, and the average `Q'_j(U)λ` at a site of the level `j` depend on `U` only through its values on the
bonds of the cone below them. The cones are those of the cone conditions `QGood1`, `QGood` of the covariance, with the
condition at a bond of the level `0` replaced by a predicate `P` on the bonds of `T^{(0)}`.

* `ConeB` (the cone of a bond), `ConeP` (the cone of a site), `ConeB_mono`, `ConeP_mono`;
* `trans_local` (the transport `𝐔(y, x)` of a block depends on the bonds of the block);
* `Mpow_local`, `Qcomp_local`, `Qpcomp_local`.
-/
import CoreLean.SFAnalytic

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFLocality

open Lattices MultiscaleAverages RelativeAverage LocalLevels LatticePaths LatticeKappa RegularAverages BlockPaths
  AverageHolo MeanTransports AxialReference AxialStraightLattice BoxGeometry StraightExtension SFAnalytic

attribute [local instance] Classical.propDecidable

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (h m k : ℕ)

/-- **The cone of a bond of the level `j`**: `P` holds at the bonds of the level `0` below it, through the boxes of the
averages. -/
def ConeB (P : Fin 4 → Site (nn h m k 0) → Prop) : (j : ℕ) → Fin 4 → Site (nn h m k j) → Prop
  | 0, κ, y => P κ y
  | j + 1, κ, y => ∀ ν z, BoxBond (up h m k j y) h κ ν z → ConeB P j ν z

/-- **The cone of a site of the level `j`**: the cones of the bonds of the block of `L y` at the level `j - 1` and the
cones of the sites of the block. -/
def ConeP (P : Fin 4 → Site (nn h m k 0) → Prop) : (j : ℕ) → Site (nn h m k j) → Prop
  | 0, _ => True
  | j + 1, y => (∀ ν z, BoxBond (up h m k j y) h 0 ν z → ConeB h m k P j ν z) ∧
      ∀ x : Pts h, ConeP P j (ofs (up h m k j y) (offP h x))

variable {h m k}

lemma ConeB_mono {P Q : Fin 4 → Site (nn h m k 0) → Prop} (hPQ : ∀ κ y, P κ y → Q κ y) :
    ∀ j κ y, ConeB h m k P j κ y → ConeB h m k Q j κ y
  | 0, κ, y, hy => hPQ κ y hy
  | j + 1, _, _, hy => fun ν z hb => ConeB_mono hPQ j ν z (hy ν z hb)

lemma ConeP_mono {P Q : Fin 4 → Site (nn h m k 0) → Prop} (hPQ : ∀ κ y, P κ y → Q κ y) :
    ∀ j y, ConeP h m k P j y → ConeP h m k Q j y
  | 0, _, _ => trivial
  | j + 1, _, ⟨hb, hs⟩ => ⟨fun ν z hz => ConeB_mono hPQ j ν z (hb ν z hz), fun x => ConeP_mono hPQ j _ (hs x)⟩

/-- **The transport `𝐔(y, x)` of a block depends only on the bonds of the block.** -/
lemma trans_local {n : ℕ} [NeZero n] {hh : ℕ} (hn : 4 * hh + 2 ≤ n) {y : Site n} {V V' : Config N n}
    (hVV : ∀ ν z, BoxBond y hh 0 ν z → V ν z = V' ν z) (x : Pts hh) : trans V y hh x = trans V' y hh x := by
  have hval := val_eq_of_pos (S := fun z => Bm y hh z ∨ Bp y hh 0 z) (fun ν z h1 h2 => hVV ν z ⟨h1, h2⟩)
  have hnd : ∀ Γ, (ordG hh x Γ).Nodup := fun Γ => (ordG_perm hh x Γ).nodup_iff.2 (by decide)
  have hhol : ∀ Γ, holG V y hh x Γ = holG V' y hh x Γ := fun Γ =>
    hol_congr_of _ fun t ht => hval t ((paths_in hn 0 (offP_inM hh x) _ (hnd Γ)).1 t ht).1
      ((paths_in hn 0 (offP_inM hh x) _ (hnd Γ)).1 t ht).2
  unfold RelativeAverage.trans RelativeAverage.expsG
  simp only [hhol]

/-- **The levels are local**: configurations which agree on the cone of a bond have the same level there. -/
theorem Mpow_local_small_dims (hn : ∀ l, 4 * h + 2 ≤ nn h m k l) (U U' : Config N (nn h m k 0)) :
    ∀ j κ y, ConeB h m k (fun μ z => U μ z = U' μ z) j κ y →
      Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j κ y =
        Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U' j κ y
  | 0, _, _, hy => hy
  | j + 1, κ, y, hy => by
      have h42 : 4 * h + 2 ≤ nn h m k j := hn j
      show Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j
          (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) κ y =
        Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j
          (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U' j) κ y
      rw [Mcfg_LogM, Mcfg_LogM]
      exact avgM_local h42 fun ν z h1 h2 => Mpow_local_small_dims hn U U' j ν z (hy ν z ⟨h1, h2⟩)

/-- Version with the stronger dimension hypothesis. -/
theorem Mpow_local (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (U U' : Config N (nn h m k 0)) :
    ∀ j κ y, ConeB h m k (fun μ z => U μ z = U' μ z) j κ y →
      Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j κ y =
        Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U' j κ y := by
  exact Mpow_local_small_dims (fun l => le_trans (by omega) (hn l)) U U'

set_option maxHeartbeats 3200000 in
/-- **The averages of `1`-forms are local** in the configuration. -/
theorem Qcomp_local_small_dims (hn : ∀ l, 4 * h + 2 ≤ nn h m k l) (U U' : Config N (nn h m k 0)) (B : Form1 N (nn h m k 0)) :
    ∀ j κ y, ConeB h m k (fun μ z => U μ z = U' μ z) j κ y →
      Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j B κ y =
        Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U' j B κ y
  | 0, _, _, _ => rfl
  | j + 1, κ, y, hy => by
      have h42 : 4 * h + 2 ≤ nn h m k j := hn j
      set y' := up h m k j y
      set V := Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j
      set V' := Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U' j
      have e1 : Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U (j + 1) B κ y =
          Qlin V y' κ h (restrictF (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j B) (InBoxB y' h κ)) :=
        Qlin_restrict h42 V _ y' κ
      have e2 : Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U' (j + 1) B κ y =
          Qlin V' y' κ h (restrictF (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U' j B) (InBoxB y' h κ)) :=
        Qlin_restrict h42 V' _ y' κ
      have hf : (fun B' => relLog V B' y' κ h) = (fun B' => relLog V' B' y' κ h) :=
        relLog_fun_local h42 fun ν z h1 h2 => Mpow_local_small_dims hn U U' j ν z (hy ν z ⟨h1, h2⟩)
      have hQ : Qlin V y' κ h = Qlin V' y' κ h := by
        unfold Qlin; rw [hf]
      have hr : restrictF (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j B) (InBoxB y' h κ) =
          restrictF (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U' j B) (InBoxB y' h κ) := by
        funext ν z
        simp only [restrictF]
        split_ifs with hz
        · exact Qcomp_local_small_dims hn U U' B j ν z (hy ν z hz)
        · rfl
      rw [e1, e2, hQ, hr]

/-- Version with the stronger dimension hypothesis. -/
theorem Qcomp_local (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (U U' : Config N (nn h m k 0)) (B : Form1 N (nn h m k 0)) :
    ∀ j κ y, ConeB h m k (fun μ z => U μ z = U' μ z) j κ y →
      Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j B κ y =
        Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U' j B κ y := by
  exact Qcomp_local_small_dims (fun l => le_trans (by omega) (hn l)) U U' B

set_option maxHeartbeats 3200000 in
/-- **The averages of `0`-forms are local** in the configuration. -/
theorem Qpcomp_local (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (U U' : Config N (nn h m k 0)) (lam : Form0 N (nn h m k 0)) :
    ∀ j y, ConeP h m k (fun μ z => U μ z = U' μ z) j y →
      SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j lam y =
        SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U' j lam y
  | 0, _, _ => rfl
  | j + 1, y, ⟨hb, hs⟩ => by
      have h42 : 4 * h + 2 ≤ nn h m k j := le_trans (by omega) (hn j)
      have e : ∀ W : Config N (nn h m k 0), SequenceOperators.Qpcomp h m k (fun _ => True)
          (fun W => LogM (W : Mat)) W (j + 1) lam y = blockAvg (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) W j)
            (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) W j lam) (up h m k j y) h :=
        fun W => rfl
      have ht : ∀ x, trans (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (up h m k j y) h x =
          trans (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U' j) (up h m k j y) h x :=
        trans_local h42 (fun ν z hz => Mpow_local hn U U' j ν z (hb ν z hz))
      have hq : ∀ x : Pts h, SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j lam
          (ofs (up h m k j y) (offP h x)) = SequenceOperators.Qpcomp h m k (fun _ => True)
            (fun W => LogM (W : Mat)) U' j lam (ofs (up h m k j y) (offP h x)) :=
        fun x => Qpcomp_local hn U U' lam j _ (hs x)
      rw [e U, e U']
      simp only [blockAvg, ht, hq]

end SFLocality
end CoreLean

end
