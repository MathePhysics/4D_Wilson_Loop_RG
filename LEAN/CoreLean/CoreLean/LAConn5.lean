module

public import CoreLean.LAConn4
public import CoreLean.CubeGeometry
public import CoreLean.RemCubeLift
public import CoreLean.ParamLocalisationD
public import CoreLean.LAConn3

@[expose] public section

/-! # Enlargements, parameters joined to a centre, and domains

* `WConn.biUnion`: a union of wall-connected blocks `B(c)`, `c ∈ W`, over a wall-connected `W`, with `c ∈ B(c)` and
  blocks of neighbours which meet, is wall-connected.
* `touchCells_wconn`: the cubes which touch a cube of a wall-connected set `W` form a wall-connected set; the cubes
  touching `c` are the lattice points within the distance `s` of `c` (`cells_touch_iff`), a ball (`lat_ball_wconn`),
  and a neighbour of `c` touches `c`. Hence `enl2Cells_wconn`: `Y₀^{∼2}` is wall-connected with `Y₀`
  (`enl2Cells_eq`).
* `liftT_reach_wconn`: a term of the parameters `σ` of a centre `C` whose lift has its cubes joined to `C` inside
  `C ∪ σ` (`reachCells`) vanishes unless `C ∪ σ` is wall-connected, when `C` is.
* `isLocDomain_of_wconn`: a wall-connected set of centres of `π_n` is the set of the centres of a domain of `𝐃_n`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace Lattices

open WalkFamilies

variable {p : ℝ}

/-- **A union of overlapping wall-connected blocks over a wall-connected index set is wall-connected.** -/
lemma WConn.biUnion {a : ℝ} {W : Set (Tor p)} (hW : WConn a W) (B : Tor p → Set (Tor p))
    (hB : ∀ c ∈ W, WConn a (B c)) (hadj : ∀ u v, StepIn p a W u v → (B u ∩ B v).Nonempty) :
    WConn a (⋃ c ∈ W, B c) := by
  intro x hx y hy
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx
  obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
  have hsub : ∀ c ∈ W, B c ⊆ ⋃ c ∈ W, B c := fun c hc => subset_biUnion_of_mem (u := B) hc
  have key : ∀ v, Relation.ReflTransGen (StepIn p a W) u v → ∀ y ∈ B v,
      Relation.ReflTransGen (StepIn p a (⋃ c ∈ W, B c)) x y := by
    intro v huv
    induction huv with
    | refl => exact fun y hy => reach_mono (hsub u hu) (hB u hu x hxu y hy)
    | tail _ hst ih =>
      intro y hy
      obtain ⟨z, hz1, hz2⟩ := hadj _ _ hst
      exact (ih z hz1).trans (reach_mono (hsub _ hst.2.1) (hB _ hst.2.1 z hz2 y hy))
  exact key v (hW u hu v hv) y hyv

end Lattices

namespace GridMaps

open Lattices WalkFamilies RetainedSmallField

variable {S : SeqDom} {m n : ℕ}

/-- **The cubes which touch a cube of a wall-connected set form a wall-connected set.** -/
theorem touchCells_wconn (hmn : m + n ≤ S.mT + S.k) {W : Set (Tor (ellT S.L S.mT))}
    (hWL : W ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n)) (hW : WConn (piSide (S := S) m n) W) :
    WConn (piSide (S := S) m n) (touchCells S (piSide (S := S) m n) W) := by
  set s := piSide (S := S) m n with hsdef
  have hs : 0 < s := piSide_pos m n
  have hp : ellT S.L S.mT = ((2 * S.L ^ (S.mT + S.k - (m + n)) : ℕ) : ℝ) * s := by
    rw [hsdef, ← GridMaps.gridSide_eq_piSide (S := S)]
    exact RetainedSmallField.ellT_eq_gridSide S hmn
  set B : Tor (ellT S.L S.mT) → Set (Tor (ellT S.L S.mT)) :=
    fun c => {c' | c' ∈ Lat (ellT S.L S.mT) s ∧ Touch S s c c'}
  have htouch : ∀ c c', Touch S s c c' ↔ dist c' c ≤ s := fun c c' => by
    rw [dist_eq_norm]; exact CubeGeometry.cells_touch_iff
  have e : touchCells S s W = ⋃ c ∈ W, B c := by
    ext c'
    simp only [touchCells, mem_ofPred_eq, mem_iUnion, B, exists_prop]
    constructor
    · rintro ⟨hc', c, hc, ht⟩; exact ⟨c, hc, hc', ht⟩
    · rintro ⟨c, hc, hc', ht⟩; exact ⟨hc', c, hc, ht⟩
  rw [e]
  refine WConn.biUnion hW B (fun c _ => ?_) fun u v huv => ⟨v, ⟨hWL huv.2.1, ?_⟩, hWL huv.2.1, ?_⟩
  · obtain ⟨yt, hyt⟩ := exists_lift_torus (S := S) c
    have eB : B c = {c' | c' ∈ Lat (ellT S.L S.mT) s ∧ dist c' (projT (ellT S.L S.mT) yt) ≤ s} := by
      ext c'
      simp only [B, mem_ofPred_eq, htouch, hyt]
    rw [eB]
    exact lat_ball_wconn hs hp yt hs.le
  · rw [htouch]
    obtain ⟨-, -, μ, h⟩ := huv
    have hn : ‖(Pi.single μ ((s : ℝ) : AddCircle (ellT S.L S.mT)) : Tor (ellT S.L S.mT))‖ ≤ s := by
      refine (pi_norm_le_iff_of_nonneg hs.le).2 fun ν => ?_
      rcases eq_or_ne ν μ with rfl | hν
      · rw [Pi.single_eq_same]; exact (norm_coe_le s).trans (abs_of_pos hs).le
      · rw [Pi.single_eq_of_ne hν, norm_zero]; exact hs.le
    rw [dist_eq_norm]
    rcases h with h | h
    · rw [h, add_sub_cancel_left]; exact hn
    · rw [h, sub_add_cancel_left, norm_neg]; exact hn
  · rw [htouch, dist_self]; exact hs.le

end GridMaps

namespace RetainedUnit

open Lattices SeqDom SequenceAverages WalkFamilies RemainderLocal

section Inst

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`Y₀^{∼2}` is wall-connected with `Y₀`.** -/
theorem enl2Cells_wconn (hmn : S.mM + n ≤ (TT).mT + (TT).k) {Y₀ : Finset (Tor (ellT (TT).L (TT).mT))}
    (hY₀ : ∀ c ∈ Y₀, c ∈ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n))
    (h : WConn (piSide (S := TT) S.mM n) (Y₀ : Set (Tor (ellT (TT).L (TT).mT)))) :
    WConn (piSide (S := TT) S.mM n)
      ((enl2Cells S n mw hmw' hC hmn Y₀ : Finset _) : Set (Tor (ellT (TT).L (TT).mT))) := by
  rw [GridMaps.enl2Cells_eq S n mw hmw' hC hmn hY₀, GridMaps.coe_touchFin]
  refine GridMaps.touchCells_wconn hmn (fun c hc => GridMaps.touchFin_lat hmn Y₀ c hc) ?_
  rw [GridMaps.coe_touchFin]
  exact GridMaps.touchCells_wconn hmn hY₀ h

/-- **A term of the parameters of a centre whose cubes are joined to it vanishes off the wall-connected unions.** -/
theorem liftT_reach_wconn {M : Type*} [AddCommMonoid M] (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (C σ₀ : Finset (Tor (ellT (TT).L (TT).mT)))
    (h : Finset σ₀ → M) (σ : Finset (Tor (ellT (TT).L (TT).mT)))
    (hne : liftT σ₀ (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n (C : Set (Tor (ellT (TT).L (TT).mT)))
      (finT τ : Set (Tor (ellT (TT).L (TT).mT)))) h σ ≠ 0)
    (hC' : WConn (piSide (S := TT) S.mM n) (C : Set (Tor (ellT (TT).L (TT).mT)))) :
    WConn (piSide (S := TT) S.mM n) (((C ∪ σ : Finset _)) : Set (Tor (ellT (TT).L (TT).mT))) := by
  unfold liftT at hne
  split_ifs at hne with hc
  · obtain ⟨hσ, hP⟩ := hc
    have hfin : (finT (liftF σ₀ σ) : Set (Tor (ellT (TT).L (TT).mT))) = (σ : Set _) := by
      unfold finT; rw [map_liftF hσ]
    rw [Finset.coe_union]
    refine WConn.reach hC' fun c hc => ?_
    have hc' : c ∈ σ₀ := hσ hc
    have hmem : (⟨c, hc'⟩ : σ₀) ∈ liftF σ₀ σ := by
      simp only [liftF, Finset.mem_filter, Finset.mem_attach, true_and]; exact hc
    obtain ⟨c₀, hc₀, hr⟩ := hP _ hmem
    rw [hfin] at hr
    exact ⟨c₀, hc₀, hr⟩
  · exact absurd rfl hne

/-- **A wall-connected set of centres of `π_n` is the set of the centres of a domain of `𝐃_n`.** -/
theorem isLocDomain_of_wconn (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n))
    (h : WConn (piSide (S := TT) S.mM n) (Y : Set (Tor (ellT (TT).L (TT).mT)))) :
    RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y) := by
  refine ⟨((Y : Finset _) : Set (Tor (ellT (TT).L (TT).mT))), fun c hc => hYL c hc, ?_, fun c hc c' hc' => ?_⟩
  · rfl
  · have hr := h c hc c' hc'
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact (ih hab.1).tail ⟨hab.1, hab.2.1, hab.2.2⟩

end Inst

end RetainedUnit
end CoreLean
