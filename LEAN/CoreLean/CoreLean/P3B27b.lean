module

public import CoreLean.P3B27a
public import CoreLean.P3B26b

@[expose] public section

/-! # `lem:layer-pair`(i), P3B27b: the averaging boxes depend only on the region

* `coneB_region_all`: a property of the bonds of the region of a bond holds on the cones of all the region bonds of all
  levels.
* `boxesGood_transfer`: the logarithm conditions on the boxes of the region (`AveragingBoxesGood`) pass to a field
  which agrees on the bonds of the region (`Mpow_local`, `goodAt_local`, `loopsGood_local`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedRegionalRegularAverages

open LatticePaths LatticeKappa BlockPaths RegularAverages RelativeAverage
  MultiscaleAverages LevelsBridge AxialStraightLattice BoxGeometry AverageHolo MeanTransports AxialReference
  StraightExtension SFLocality

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "loga" => (fun W : GLN => LogM (W : Mat))

theorem coneB_region_all (h m k nl : ℕ) (μ : Fin 4) (hnl : nl ≤ k) (hSize : ∀ l, 4 * h + 4 ≤ nn h m k l)
    (c0 : Fin 4 → ℤ) (P : Fin 4 → Site (nn h m k 0) → Prop)
    (hP : ∀ ρ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
      P ρ (img h (baseOf h m k c0 nl 0) 0 x)) :
    ∀ l ≤ nl, ∀ κ x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single κ 1) →
      ConeB h m k P l κ (img h (baseOf h m k c0 nl l) l x) := by
  let base := baseOf h m k c0 nl
  intro l
  induction l with
  | zero => intro _ κ x hx r₀ r₁; exact hP κ x hx r₀ r₁
  | succ l ih =>
    intro hl κ x hx r₀ r₁ ν z hz
    have hlk : l < k := by omega
    have hup := up_img h m k base l hlk (base_up h m k c0 nl l (by omega) hlk) x hx
    rw [hup] at hz
    obtain ⟨x', hx', s₀, s₁, rfl⟩ := rq_box_site (hSize l) (base l) hx r₀ r₁ hz
    exact ih (by omega) ν x' hx' s₀ s₁

/-- **The averaging boxes depend only on the region.** -/
theorem boxesGood_transfer [NeZero N] (h m k nl : ℕ) (μ : Fin 4) (hnl : nl ≤ k)
    (hSize : ∀ l, 4 * h + 4 ≤ nn h m k l) (c0 : Fin 4 → ℤ) (U U' : Config N (nn h m k 0))
    (hUU : ∀ ρ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
      U ρ (img h (baseOf h m k c0 nl 0) 0 x) = U' ρ (img h (baseOf h m k c0 nl 0) 0 x))
    (hB : SFAnalytic.AveragingBoxesGood (baseOf h m k c0 nl) nl μ
      (fun l => Mpow h m k (fun _ => True) loga U l)) :
    SFAnalytic.AveragingBoxesGood (baseOf h m k c0 nl) nl μ
      (fun l => Mpow h m k (fun _ => True) loga U' l) := by
  let base := baseOf h m k c0 nl
  have hCone := coneB_region_all h m k nl μ hnl hSize c0 (fun ρ z => U ρ z = U' ρ z) hUU
  intro l hl ρ x hx r₀ r₁
  have hn₂ : 4 * h + 2 ≤ nn h m k l := le_trans (by omega) (hSize l)
  obtain ⟨hG0, hG1, hLoop⟩ := hB l hl ρ x hx r₀ r₁
  set z := img h (base l) l x
  have hEq (ν : Fin 4) (w : Site (nn h m k l)) (hw : BoxBond z h ρ ν w) :
      Mpow h m k (fun _ => True) loga U l ν w = Mpow h m k (fun _ => True) loga U' l ν w := by
    obtain ⟨x', hx', s₀, s₁, rfl⟩ := rq_box_site (hSize l) (base l) hx r₀ r₁ hw
    exact SFLocality.Mpow_local hSize U U' l ν _ (hCone l hl.le ν x' hx' s₀ s₁)
  exact ⟨(goodAt_local hn₂ fun ν w hw hw' => hEq ν w ⟨Or.inl hw, Or.inl hw'⟩).1 hG0,
    (goodAt_local hn₂ fun ν w hw hw' =>
      hEq ν w ⟨Or.inr (bp_of_bm_plus hn₂ hw), Or.inr (bp_of_bm_plus hn₂ hw')⟩).1 hG1,
    (loopsGood_local hn₂ fun ν w hw hw' => hEq ν w ⟨hw, hw'⟩).1 hLoop⟩

end CoreLean.RetainedRegionalRegularAverages

end
