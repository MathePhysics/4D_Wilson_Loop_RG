module

public import CoreLean.SFLocality
public import CoreLean.SFScalarTransportAnalytic

@[expose] public section

/-! Locality and covariance of the logarithm conditions on averaging cones. -/

namespace CoreLean.SFCov

open Lattices MultiscaleAverages RelativeAverage SFLocality BoxGeometry
  AxialStraightLattice LatticePaths AxialReference BlockPaths
open scoped Matrix.Norms.L2Operator

variable {N h m k : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The logarithm conditions on an averaging cone depend only on its
fine links. -/
theorem QGood1_local (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) {U V : Config N (nn h m k 0)} :
    ∀ j ρ y, ConeB h m k (fun i x => U i x = V i x) j ρ y →
      QGood1 h m k U j ρ y → QGood1 h m k V j ρ y := by
  intro j
  induction j with
  | zero => intros; trivial
  | succ l ih =>
      intro ρ y hLocal hGood
      let z := up h m k l y
      have hn₂ : 4 * h + 2 ≤ nn h m k l := le_trans (by omega) (hn l)
      have hEq (ν : Fin 4) (x : Site (nn h m k l)) (hx : BoxBond z h ρ ν x) :
          Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U l ν x =
          Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) V l ν x :=
        Mpow_local hn U V l ν x (hLocal ν x hx)
      obtain ⟨h₀, h₁, hLoop, hRec⟩ := hGood
      refine ⟨?_, ?_, (loopsGood_local hn₂ fun ν x hx hx' => hEq ν x ⟨hx, hx'⟩).1 hLoop,
        fun ν x hx => ih ν x (hLocal ν x hx) (hRec ν x hx)⟩
      · exact (goodAt_local hn₂ fun ν x hx hx' => hEq ν x ⟨Or.inl hx, Or.inl hx'⟩).1 h₀
      · exact (goodAt_local hn₂ fun ν x hx hx' =>
          hEq ν x ⟨Or.inr (bp_of_bm_plus hn₂ hx), Or.inr (bp_of_bm_plus hn₂ hx')⟩).1 h₁

/-- A unitary gauge transformation preserves the logarithm conditions
at every level of an averaging cone. -/
theorem QGood1_gauge_unitary (U : Config N (nn h m k 0)) (u : Site (nn h m k 0) → Matˣ)
    (hu : ∀ x, (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∀ j ≤ k, ∀ ρ y, QGood1 h m k U j ρ y → QGood1 h m k (U.gauge u) j ρ y := by
  intro j
  induction j with
  | zero => intros; trivial
  | succ l ih =>
      intro hl ρ y h
      obtain ⟨h₀, h₁, hLoop, hRec⟩ := h
      have hlk : l ≤ k := by omega
      have hu' : ∀ x, ((u ∘ ups h m k l) x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun x => hu (ups h m k l x)
      rw [QGood1, Mpow_gauge h m k U u l hlk]
      exact ⟨(goodAt_gauge hu').2 h₀, (goodAt_gauge hu').2 h₁, (loopsGood_gauge hu').2 hLoop,
        fun ν x hx => ih hlk ν x (hRec ν x hx)⟩

end CoreLean.SFCov

namespace CoreLean.SFAnalytic

open Lattices MultiscaleAverages RelativeAverage BoxGeometry LatticePaths BlockPaths AxialStraightLattice
open scoped Matrix.Norms.L2Operator

variable {N h m k : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The regional box conditions imply the scalar averaging condition
throughout the region. -/
theorem QGood_of_boxes {j : ℕ} {μ : Fin 4} (hj : j ≤ k)
    (base : ∀ l, Site (nn h m k l))
    (hbase : ∀ l < j, up h m k l (base (l + 1)) = base l)
    (U : Config N (nn h m k 0))
    (hBoxes : AveragingBoxesGood base j μ
      (fun l => Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U l)) :
    ∀ l ≤ j, ∀ y, Lat (Lz h) l y → Rg h j μ l y →
      SFCov.QGood h m k U l (img h (base l) l y) := by
  intro l
  induction l with
  | zero => intros; trivial
  | succ l ih =>
      intro hl y hy hR
      have hlt : l < j := by omega
      have hup := LevelsBridge.up_img h m k base l (hlt.trans_le hj) (hbase l hlt) y hy
      have hGood : GoodAt (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U l)
          (img h (base l) l y) h := by
        obtain ⟨x, b, hx, hx₀, hx₁, hEnd⟩ := rg_end_img (base l) hl hy hR
        rw [hEnd]
        obtain ⟨hG₀, hG₁, _⟩ := hBoxes l hlt μ x hx hx₀ hx₁
        cases b
        · simpa only [endW, Bool.false_eq_true, ite_false, ofs_zero] using hG₀
        · exact hG₁
      rw [SFCov.QGood, hup]
      refine ⟨hGood.expsG_le, fun p => ?_⟩
      rw [img_add (base l) (CoreLean.AxialStraightLattice.lat_le hy)]
      exact ih hlt.le _ (lat_add_smul (CoreLean.AxialStraightLattice.lat_le hy) _) (rg_site hR p)

end CoreLean.SFAnalytic
