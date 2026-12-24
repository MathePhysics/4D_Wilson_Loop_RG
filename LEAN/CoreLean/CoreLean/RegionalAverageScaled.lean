module

public import CoreLean.WalkDirichletWidePlaquettes
public import CoreLean.WalkTransLoc
public import CoreLean.RegionalLevelData

@[expose] public section

/-! The scaled reference plaquettes on an actual row of the averaging recursion. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks RegularAverages AxialStraightLattice
  BoxGeometry LatticeKappa LatticePaths RelativeAverage

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "h[" S "]" => SequenceAverages.hS S
local notation "sites[" S "]" => MultiscaleAverages.nn (h[S]) (SeqDom.mT S) (SeqDom.k S)

/-- The scale loss of one reference-plaquette averaging step. -/
def regionalPlaquetteScale (h : ℕ) : ℝ := ((((2*h+1 : ℕ) : ℝ)^2)⁻¹)

theorem regionalPlaquetteScale_pow_le (h n : ℕ) :
    regionalPlaquetteScale h ^ n ≤ ((((2*h+1 : ℕ) : ℝ)^n)⁻¹) := by
  let L : ℝ := ((2*h+1 : ℕ) : ℝ)
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast (show 1 ≤ 2*h+1 by omega)
  have hP := one_le_pow₀ hL (n := n)
  change ((L^2)⁻¹)^n ≤ (L^n)⁻¹
  rw [inv_pow, ← pow_mul, mul_comm, pow_mul]
  exact inv_anti₀ (zero_lt_one.trans_le hP) (le_self_pow₀ hP two_ne_zero)

/-- The initial plaquettes read by the actual row, normalized at the row scale. -/
def RegionalScaledPlaquettes (S : SeqDom) (j : ℕ) (y : Fine[S]) (μ : Fin 4)
    (U : Config N (SequenceAverages.N0 S)) (α : ℝ) : Prop :=
  ∀ i k z, Lat (Lz (h[S])) 0 z → Rg (h[S]) j μ 0 z →
    Rg (h[S]) j μ 0 (z + Pi.single i 1) →
    Rg (h[S]) j μ 0 (z + Pi.single k 1) →
    Rg (h[S]) j μ 0 (z + Pi.single i 1 + Pi.single k 1) →
    hs ((plaq U i k (y + fun σ => (z σ : ZMod (SequenceAverages.N0 S))) : Mat) - 1) ≤
      α * regionalPlaquetteScale (h[S]) ^ j

/-- Curvature at the reference plaquettes of the averaging boxes. -/
def RegionalReferenceBoxBounds (S : SeqDom) (j : ℕ) (μ : Fin 4)
    (base : ∀ l, Site (sites[S] l)) (U : ∀ l, Config N (sites[S] l)) (a : ℕ → ℝ) : Prop :=
  ∀ l < j, ∀ ρ x, RB (h[S]) j μ (l+1) x ρ →
    ∀ i k z, PlaqIn (boxR (img (h[S]) (base l) l x) (loD (h[S])) (hiD (h[S]) ρ ρ)) i k z →
      hs ((plaq (U l) i k z : Mat)-1) ≤ a l

theorem regional_average_up (S : SeqDom) {j : ℕ} {y : Fine[S]} (hy : InLat S.L j y)
    (hj : j ≤ S.k) (l : ℕ) (hl : l < j) (x : Fin 4 → ℤ) (hx : Lat (Lz (h[S])) (l+1) x) :
    let base := LevelsBridge.baseOf (h[S]) S.mT S.k (c0Of S hy) j
    MultiscaleAverages.up (h[S]) S.mT S.k l (img (h[S]) (base (l+1)) (l+1) x) =
      img (h[S]) (base l) l x := by
  intro base
  exact LevelsBridge.up_img (h[S]) S.mT S.k base l (hl.trans_le hj)
    (LevelsBridge.base_up (h[S]) S.mT S.k (c0Of S hy) j l hl (hl.trans_le hj)) x hx

/-- Propagation of the reference plaquette bound uses only the fine
plaquettes of the averaging row. -/
theorem regional_reference_boxes_of_scaled_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hN : 1 ≤ N) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (S : SeqDom),
      (∀ l, 4 * h[S] + 4 ≤ sites[S] l) →
      ∀ (j : ℕ) (y : Fine[S]) (hy : InLat S.L j y), j ≤ S.k →
      ∀ (μ : Fin 4) (U₀ : Config N (SequenceAverages.N0 S)), IsGField G U₀ →
      ∀ α : ℝ, 0 ≤ α → α ≤ c₂ → RegionalScaledPlaquettes S j y μ U₀ α →
      RegionalReferenceBoxBounds S j μ (LevelsBridge.baseOf (h[S]) S.mT S.k (c0Of S hy) j)
        (VBchain (h[S]) S.mT S.k G U₀) (fun l => 2 * (α * regionalPlaquetteScale (h[S]) ^ (j-l))) := by
  classical
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨c₂,hc₂,hPL⟩ := RelativeAverage.plaq_levels G hGc hN
  refine ⟨c₂,hc₂,?_⟩
  intro S hn j y hy hj μ U₀ hU₀ α hα hα₂ hPla
  let h := h[S]
  let base := LevelsBridge.baseOf h S.mT S.k (c0Of S hy) j
  let V := VBchain h S.mT S.k G U₀
  have hV : ∀ l, IsGField G (V l) := VBchain_mem h S.mT S.k G hGc U₀ hU₀
  have hh : 1 ≤ h := by
    dsimp only [h,SequenceAverages.hS]
    have := S.three_le_L
    omega
  have hbase : ∀ i k z, Lat (Lz h) 0 z → Rg h j μ 0 z →
      Rg h j μ 0 (z + Pi.single i 1) → Rg h j μ 0 (z + Pi.single k 1) →
      Rg h j μ 0 (z + Pi.single i 1 + Pi.single k 1) →
      hs ((plaq (V 0) i k (img h (base 0) 0 z) : Mat)-1) ≤ α*regionalPlaquetteScale h ^ j := by
    intro i k z hz h0 h1 h2 h3
    rw [show base 0 = y from baseOf_zero S hy,img_zero]
    exact hPla i k z hz h0 h1 h2 h3
  have hRec (l : ℕ) (hl : l < j) (ρ : Fin 4) (z : Fin 4 → ℤ) (hz : Lat (Lz h) (l+1) z) :
      V (l+1) ρ (img h (base (l+1)) (l+1) z) =
        avgB G (V l) (img h (base l) l z) ρ (2*h+1) (BlockPaths.offP h) (BlockPaths.ordG h) := by
    dsimp only [V,VBchain]
    have hUp : MultiscaleAverages.up h S.mT S.k l (img h (base (l+1)) (l+1) z) =
        img h (base l) l z := regional_average_up S hy hj l hl z hz
    rw [hUp]
  have hLevel (l : ℕ) (hl : l ≤ j) (i k : Fin 4) (hik : i ≠ k) (z : Fin 4 → ℤ)
      (hz : Lat (Lz h) l z) (r0 : Rg h j μ l z)
      (r1 : Rg h j μ l (z + Lz h^l • Pi.single i 1))
      (r2 : Rg h j μ l (z + Lz h^l • Pi.single k 1)) :
      hs ((plaq (V l) i k (img h (base l) l z) : Mat)-1) ≤
        2*(α*regionalPlaquetteScale h ^ (j-l)) :=
    hPL h hh j μ (sites[S]) hn base V (fun l _ => hV l)
      (BlockPaths.offP h) (BlockPaths.ordG h) (by simp [BlockPaths.Pts])
      (fun x => BlockPaths.card_ords_pos (BlockPaths.offP h x))
      (BlockPaths.offP_inM h) (BlockPaths.ordG_perm h)
      α hα hα₂ hbase l hl (fun m hm ρ z hz _ _ => hRec m (hm.trans_le hl) ρ z hz)
      i k hik z hz r0 r1 r2
  intro l hl ρ x hx i k z hz
  obtain ⟨x',hx',s0,s1,s2,rfl⟩ := RelativeAverage.box_plaq (hn l) (base l)
    hx.1 hx.2.1 hx.2.2 hz
  by_cases hik : i = k
  · subst k
    rw [LatticePaths.plaq_self,Units.val_one,sub_self,show hs (0 : Mat) = 0 from CoreLean.SupportCont.hs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg hα (pow_nonneg (by unfold regionalPlaquetteScale; positivity) _))
  · exact hLevel l hl.le i k hik x' hx' s0 s1 s2

end CoreLean.SFBounds

end
