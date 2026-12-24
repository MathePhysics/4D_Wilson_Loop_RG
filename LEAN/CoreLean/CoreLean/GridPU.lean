module

public import CoreLean.GridRegion
public import CoreLean.GridPerm

@[expose] public section

/-! # The partition of unity under a grid map

The profile `φ_□` of a cube of the grid of the walk sequence, evaluated at a fine site, depends only on the minimal
representatives of the coordinate differences between the site and the site below the centre of `□`, and on the side
`L^{m_M + j}` of `□` in the unit `a₀` (`phi_lift_vma`). A grid map preserves those differences for points of `X`
(`GridMap.valMinAbs_sub`) and carries the site below the centre of `□` to that of the image cube
(`GridMap.ciSite_cubeMap`), so `φ_{τ□}(τx) = φ_□(x)` (`GridMap.phi_map`).

The cubes of `𝒟` whose profiles do not vanish at `x` lie in `□̃⁰ ∋ x` (`mem_enl_of_phi_ne`), have the level `n`, and
correspond under the grid map to those of `𝒟'` at `τx`: injectively (`ciSite_inj`, `GridMap.cubeMap_injOn`), and onto
(`GridMap.box_image`, `exists_ciSite`, `GridMap.cubeMap_preimage`), with the membership in `𝒟` carried both ways
(`inD_cubeMap`, `inD_of_cubeMap`). Hence `N'²(τx) = N²(x)` (`N2_map`) and `h'_{τ□}(τx) = h_□(x)` (`hpu_map`). -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkBridge PartitionUnity WalkLocal WalkFamilies

variable {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **The profile of a cube at a fine site**: `φ_□(x) = ∏_μ prof(|d_μ - ½| / L^{m_M + j})`, where
`d_μ = vma(x_μ - c_μ)` and `c` is the site below the centre of `□`. -/
theorem phi_lift_vma (q : (WalkBridge.toScales T hM hR).Idx) (x : Site (SequenceAverages.N0 T)) :
    (WalkBridge.toScales T hM hR).φ q (WalkBridge.lift T x) =
      ∏ μ, prof (|(((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ) - 1 / 2| / ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℝ)) := by
  unfold PartitionUnity.Scales.φ phiT
  refine Finset.prod_congr rfl fun μ _ => ?_
  unfold gT
  have heta := eta_pos (k := T.k) T.Lpos
  -- the norm of the difference on the circle
  have hn : ‖((WalkBridge.lift T x μ - cen ((WalkBridge.toScales T hM hR).s q.1) q.2 μ : ℝ) :
      AddCircle (ellT T.L T.mT))‖ = |(((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ) - 1 / 2| * eta T.L T.k := by
    rw [AddCircle.coe_sub]
    have h1 : ((WalkBridge.lift T x μ : ℝ) : AddCircle (ellT T.L T.mT)) = T.ef x μ :=
      congrFun (WalkBridge.qT_lift T x) μ
    have h2 : ((cen ((WalkBridge.toScales T hM hR).s q.1) q.2 μ : ℝ) : AddCircle (ellT T.L T.mT)) =
        cubeC hM hR (q := q) μ := rfl
    rw [h1, h2, cubeC_eq]
    exact norm_site_sub_half T x _ μ
  have hn2 : |rep (WalkBridge.toScales T hM hR).hℓ
      (WalkBridge.lift T x μ - cen ((WalkBridge.toScales T hM hR).s q.1) q.2 μ)| =
      |(((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ) - 1 / 2| * eta T.L T.k := by
    rw [← WalkBridge.norm_coe_eq_rep]
    exact hn
  -- the side of the cube in the unit `a₀`
  have hs : (WalkBridge.toScales T hM hR).s q.1 = ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℝ) * eta T.L T.k := by
    show ((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k q.1 = _
    unfold sp
    push_cast
    ring
  have hLp : (0 : ℝ) < ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℝ) := by exact_mod_cast pow_pos T.Lpos _
  rw [prof_eq, prof_eq, abs_div, abs_div, abs_abs]
  rw [hn2]
  rw [hs, abs_of_pos (mul_pos hLp heta), abs_of_pos hLp, mul_div_mul_right _ _ heta.ne']

/-- **A grid map carries the profiles**: `φ_{τ□}(τx) = φ_□(x)` for a cube of level at most `n + 1` whose reference
site and site below the centre lie in `X`, and `x ∈ X`. -/
theorem GridMap.phi_map (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hq : (q.1 : ℕ) ≤ n + 1)
    (href : refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ∈ X) (hci : ciSite q ∈ X)
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X) :
    (WalkBridge.toScales T' hM' hR').φ (τ.cubeMap (hM' := hM') (hR' := hR') hk q) (WalkBridge.lift T' (τ.map x)) =
      (WalkBridge.toScales T hM hR).φ q (WalkBridge.lift T x) := by
  rw [phi_lift_vma, phi_lift_vma, τ.ciSite_cubeMap hk hL hmM q hq href hci, τ.cubeMap_level hk q, hL, hmM]
  refine (Equiv.prod_comp τ.σ _).symm.trans (Finset.prod_congr rfl fun μ _ => ?_)
  rw [τ.valMinAbs_sub hx hci μ]

/-- `P_j · L^{m_M + j} = N₀`: the cubes of level `j` tile the torus. -/
lemma P_mul_side (q1 : Fin (T.k + 1)) :
    T.L ^ (T.mM + (q1 : ℕ)) * (WalkBridge.toScales T hM hR).P q1 = SequenceAverages.N0 T := by
  have hi : (q1 : ℕ) ≤ T.k := Nat.lt_succ_iff.1 q1.2
  have hmT : T.mM ≤ T.mT := T.mM_le
  show T.L ^ (T.mM + (q1 : ℕ)) * (2 * T.L ^ (T.mT - T.mM + (T.k - q1))) = _
  rw [SequenceAverages.N0_eq, mul_left_comm, ← pow_add]
  congr 2
  omega

lemma P_pos (q1 : Fin (T.k + 1)) : 0 < (WalkBridge.toScales T hM hR).P q1 := by
  show 0 < 2 * T.L ^ (T.mT - T.mM + (T.k - (q1 : ℕ)))
  have := T.Lpos
  positivity

/-- **The coordinates of the site below the centre**: `L^{m_M + j}c_ν + half`. -/
lemma ciSite_val (q : (WalkBridge.toScales T hM hR).Idx) (ν : Fin 4) :
    (ciSite q ν).val = T.L ^ (T.mM + (q.1 : ℕ)) * (q.2 ν).val + Blocks.half T.L (T.mM + (q.1 : ℕ)) := by
  have hNP := P_mul_side (hM := hM) (hR := hR) q.1
  have : NeZero ((WalkBridge.toScales T hM hR).P q.1) := ⟨(P_pos (hM := hM) (hR := hR) q.1).ne'⟩
  have hv : (q.2 ν).val < (WalkBridge.toScales T hM hR).P q.1 := ZMod.val_lt _
  have hh : 2 * Blocks.half T.L (T.mM + (q.1 : ℕ)) + 1 = T.L ^ (T.mM + (q.1 : ℕ)) :=
    Blocks.two_half_add_one T.L_odd _
  have e : ciSite q ν = ((T.L ^ (T.mM + (q.1 : ℕ)) * (q.2 ν).val + Blocks.half T.L (T.mM + (q.1 : ℕ)) : ℕ) :
      ZMod (SequenceAverages.N0 T)) := by
    simp only [ciSite, WalkLocal.cubeCI]
    push_cast
    ring
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt]
  calc T.L ^ (T.mM + (q.1 : ℕ)) * (q.2 ν).val + Blocks.half T.L (T.mM + (q.1 : ℕ))
      < T.L ^ (T.mM + (q.1 : ℕ)) * (q.2 ν).val + T.L ^ (T.mM + (q.1 : ℕ)) := by omega
    _ = T.L ^ (T.mM + (q.1 : ℕ)) * ((q.2 ν).val + 1) := by ring
    _ ≤ T.L ^ (T.mM + (q.1 : ℕ)) * (WalkBridge.toScales T hM hR).P q.1 := Nat.mul_le_mul_left _ hv
    _ = SequenceAverages.N0 T := hNP

/-- **A cube is determined by its level and the site below its centre.** -/
lemma ciSite_inj (q₁ q₂ : (WalkBridge.toScales T hM hR).Idx) (h1 : q₁.1 = q₂.1) (h : ciSite q₁ = ciSite q₂) :
    q₁ = q₂ := by
  obtain ⟨i, c⟩ := q₁
  obtain ⟨i', c'⟩ := q₂
  simp only at h1
  subst h1
  have : NeZero ((WalkBridge.toScales T hM hR).P i) := ⟨(P_pos (hM := hM) (hR := hR) i).ne'⟩
  have hc : c = c' := by
    funext ν
    apply ZMod.val_injective
    have hv := congrArg ZMod.val (congrFun h ν)
    rw [ciSite_val, ciSite_val] at hv
    exact Nat.eq_of_mul_eq_mul_left (pow_pos T.Lpos _) (Nat.add_right_cancel hv)
  rw [hc]

/-- **A grid map is injective on the cubes** of level at most `n + 1` whose reference sites and sites below the
centre lie in `X`. -/
theorem GridMap.cubeMap_injOn (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    {q₁ q₂ : (WalkBridge.toScales T hM hR).Idx} (hq₁ : (q₁.1 : ℕ) ≤ n + 1) (hq₂ : (q₂.1 : ℕ) ≤ n + 1)
    (href₁ : refSite (N := SequenceAverages.N0 T) T.L T.mM q₁.1 q₁.2 ∈ X) (hci₁ : ciSite q₁ ∈ X)
    (href₂ : refSite (N := SequenceAverages.N0 T) T.L T.mM q₂.1 q₂.2 ∈ X) (hci₂ : ciSite q₂ ∈ X)
    (h : τ.cubeMap (hM' := hM') (hR' := hR') hk q₁ = τ.cubeMap (hM' := hM') (hR' := hR') hk q₂) : q₁ = q₂ := by
  have hlev : q₁.1 = q₂.1 := Fin.ext (congrArg (fun p : (WalkBridge.toScales T' hM' hR').Idx => (p.1 : ℕ)) h)
  refine ciSite_inj q₁ q₂ hlev (τ.injOn hci₁ hci₂ ?_)
  rw [← τ.ciSite_cubeMap hk hL hmM q₁ hq₁ href₁ hci₁, ← τ.ciSite_cubeMap hk hL hmM q₂ hq₂ href₂ hci₂, h]

/-- **A site with the residues of a site below a centre is one**: if `y_ν ≡ half (mod L^{m_M + j})` for every `ν`,
then `y` is the site below the centre of a cube of level `j`. -/
lemma exists_ciSite (j : Fin (T.k + 1)) (y : Site (SequenceAverages.N0 T))
    (hy : ∀ ν, (y ν).val % T.L ^ (T.mM + (j : ℕ)) = Blocks.half T.L (T.mM + (j : ℕ))) :
    ∃ c : Fin 4 → ZMod ((WalkBridge.toScales T hM hR).P j),
      ciSite (⟨j, c⟩ : (WalkBridge.toScales T hM hR).Idx) = y := by
  have : NeZero ((WalkBridge.toScales T hM hR).P j) := ⟨(P_pos (hM := hM) (hR := hR) j).ne'⟩
  refine ⟨fun ν => (((y ν).val / T.L ^ (T.mM + (j : ℕ)) : ℕ) : ZMod ((WalkBridge.toScales T hM hR).P j)),
    funext fun ν => ?_⟩
  apply ZMod.val_injective
  rw [ciSite_val]
  have hlt : (y ν).val / T.L ^ (T.mM + (j : ℕ)) < (WalkBridge.toScales T hM hR).P j := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [P_mul_side]
    exact ZMod.val_lt _
  show T.L ^ (T.mM + (j : ℕ)) * (((y ν).val / T.L ^ (T.mM + (j : ℕ)) : ℕ) :
    ZMod ((WalkBridge.toScales T hM hR).P j)).val +
    Blocks.half T.L (T.mM + (j : ℕ)) = (y ν).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ← hy ν]
  exact Nat.div_add_mod _ _

/-- **The cubes near the image are images**: a cube of the second setting of level at most `n + 1` whose site below
the centre is the image of a site `y ∈ X`, with the sites within `L^{m_M + j}` of `y` in `X`, is the image of the cube
whose site below the centre is `y`. -/
theorem GridMap.cubeMap_preimage (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    (q' : (WalkBridge.toScales T' hM' hR').Idx) (hq' : (q'.1 : ℕ) ≤ n + 1) {y : Site (SequenceAverages.N0 T)}
    (hy : y ∈ X) (hτy : τ.map y = ciSite q')
    (hbox : ∀ z, (∀ ν, |(z ν - y ν).valMinAbs| ≤ ((T.L ^ (T.mM + (q'.1 : ℕ)) : ℕ) : ℤ)) → z ∈ X) :
    ∃ q : (WalkBridge.toScales T hM hR).Idx, τ.cubeMap (hM' := hM') (hR' := hR') hk q = q' ∧ ciSite q = y := by
  set j : Fin (T.k + 1) := Fin.cast (by show T'.k + 1 = T.k + 1; rw [hk]) q'.1 with hj
  have hjv : (j : ℕ) = q'.1 := rfl
  have hh : 2 * Blocks.half T.L (T.mM + (j : ℕ)) + 1 = T.L ^ (T.mM + (j : ℕ)) := Blocks.two_half_add_one T.L_odd _
  -- the residues of `y`
  have hres : ∀ ν, (y ν).val % T.L ^ (T.mM + (q'.1 : ℕ)) = Blocks.half T.L (T.mM + (q'.1 : ℕ)) := by
    intro ν
    have hd1 : T.L ^ (T.mM + (q'.1 : ℕ)) ∣ T.L ^ (T.mM + n + 1) := pow_dvd_pow _ (by omega)
    have hd2 : T.L ^ (T.mM + (q'.1 : ℕ)) ∣ SequenceAverages.N0 T := ⟨_, (P_mul_side (hM := hM) (hR := hR) j).symm⟩
    have hd3 : T.L ^ (T.mM + (q'.1 : ℕ)) ∣ SequenceAverages.N0 T' := by
      have := P_mul_side (hM := hM') (hR := hR') q'.1
      rw [hL, hmM] at this
      exact ⟨_, this.symm⟩
    have hh' : 2 * Blocks.half T.L (T.mM + (q'.1 : ℕ)) + 1 = T.L ^ (T.mM + (q'.1 : ℕ)) :=
      Blocks.two_half_add_one T.L_odd _
    have hm := τ.val_modEq hd1 hd2 hd3 hy ν
    rw [hτy, ciSite_val, hL, hmM] at hm
    have hm' : (T.L ^ (T.mM + (q'.1 : ℕ)) * (q'.2 (τ.σ ν)).val + Blocks.half T.L (T.mM + (q'.1 : ℕ))) %
        T.L ^ (T.mM + (q'.1 : ℕ)) = (y ν).val % T.L ^ (T.mM + (q'.1 : ℕ)) := by
      unfold Int.ModEq at hm
      exact_mod_cast hm
    rw [← hm', add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨c, hc⟩ := exists_ciSite (hM := hM) (hR := hR) j y hres
  refine ⟨⟨j, c⟩, ?_, hc⟩
  have hci : ciSite (⟨j, c⟩ : (WalkBridge.toScales T hM hR).Idx) ∈ X := hc ▸ hy
  have href : refSite (N := SequenceAverages.N0 T) T.L T.mM j c ∈ X := by
    have hr := refSite_mem_enl (⟨j, c⟩ : (WalkBridge.toScales T hM hR).Idx) 0
    rw [mem_enl_iff_vma, hc] at hr
    refine hbox _ fun ν => ?_
    obtain ⟨h1, h2⟩ := hr ν
    rw [← hjv]
    push_cast at h1 h2 ⊢
    rw [abs_le]
    constructor <;> linarith
  refine ciSite_inj (T := T') _ _ (Fin.ext rfl) ?_
  rw [τ.ciSite_cubeMap hk hL hmM ⟨j, c⟩ (show (j : ℕ) ≤ n + 1 by omega) href hci, hc, hτy]

/-- **A profile vanishes off the cube**: `φ_□(x) ≠ 0` implies `x ∈ □̃⁰`. -/
lemma mem_enl_of_phi_ne (q : (WalkBridge.toScales T hM hR).Idx) {x : Site (SequenceAverages.N0 T)}
    (h : (WalkBridge.toScales T hM hR).φ q (WalkBridge.lift T x) ≠ 0) : x ∈ enl q 0 := by
  rw [mem_enl_iff_vma]
  intro ν
  rw [phi_lift_vma] at h
  have hLp : (0 : ℝ) < ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℝ) := by exact_mod_cast pow_pos T.Lpos _
  have hf : prof (|(((x ν - ciSite q ν).valMinAbs : ℤ) : ℝ) - 1 / 2| / ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℝ)) ≠ 0 :=
    fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ ν) h0)
  have hlt : |(((x ν - ciSite q ν).valMinAbs : ℤ) : ℝ) - 1 / 2| / ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℝ) < 2 / 3 := by
    by_contra hc
    exact hf (prof_eq_zero (by rw [abs_of_nonneg (by positivity)]; exact not_lt.1 hc))
  rw [div_lt_iff₀ hLp] at hlt
  obtain ⟨h1, h2⟩ := abs_lt.1 hlt
  set v : ℤ := (x ν - ciSite q ν).valMinAbs
  set P : ℤ := ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ)
  have hP : ((P : ℤ) : ℝ) = ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℝ) := by simp [P]
  have hP1 : (1 : ℤ) ≤ P := by
    have : 1 ≤ T.L ^ (T.mM + (q.1 : ℕ)) := Nat.one_le_pow _ _ T.Lpos
    simp only [P]
    exact_mod_cast this
  have e1 : -P < v := by
    have : ((-P : ℤ) : ℝ) < (v : ℝ) := by push_cast; rw [hP]; linarith
    exact_mod_cast this
  have e2 : v < P + 1 := by
    have : (v : ℝ) < ((P + 1 : ℤ) : ℝ) := by push_cast; rw [hP]; linarith
    exact_mod_cast this
  constructor <;> push_cast <;> omega

/-- **The image of a box is the box of the image**: every site within `r` of `τx` (coordinatewise, minimal
representatives) is the image of a site within `r` of `x`, when the box of the radius `r` around `x` lies in `X` and
`4r ≤ N₀`. -/
theorem GridMap.box_image (τ : GridMap T T' n X) {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X) (r : ℕ)
    (hbox : ∀ z, (∀ ν, |(z ν - x ν).valMinAbs| ≤ (r : ℤ)) → z ∈ X) (hsm : 4 * r ≤ SequenceAverages.N0 T)
    {z' : Site (SequenceAverages.N0 T')} (hz' : ∀ ν, |(z' ν - τ.map x ν).valMinAbs| ≤ (r : ℤ)) :
    ∃ z, (∀ ν, |(z ν - x ν).valMinAbs| ≤ (r : ℤ)) ∧ τ.map z = z' := by
  set t : Fin 4 → ℤ := fun ν => (z' ν - τ.map x ν).valMinAbs with ht
  set z : Site (SequenceAverages.N0 T) := fun ν => x ν + ((t (τ.σ ν) : ℤ) : ZMod (SequenceAverages.N0 T)) with hzdef
  have hsm' : (4 : ℤ) * (r : ℤ) ≤ (SequenceAverages.N0 T : ℤ) := by exact_mod_cast hsm
  have hvz : ∀ ν, (z ν - x ν).valMinAbs = t (τ.σ ν) := fun ν => by
    have e : z ν - x ν = ((t (τ.σ ν) : ℤ) : ZMod (SequenceAverages.N0 T)) := by
      simp only [hzdef]; ring
    rw [e]
    obtain ⟨h1, h2⟩ := abs_le.1 (hz' (τ.σ ν))
    have htν : t (τ.σ ν) = (z' (τ.σ ν) - τ.map x (τ.σ ν)).valMinAbs := rfl
    have hN0 : (0 : ℤ) < (SequenceAverages.N0 T : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    exact Blocks.valMinAbs_intCast (by omega) (by omega)
  have hzb : ∀ ν, |(z ν - x ν).valMinAbs| ≤ (r : ℤ) := fun ν => by rw [hvz ν]; exact hz' _
  refine ⟨z, hzb, funext fun ν' => ?_⟩
  obtain ⟨ν, rfl⟩ := τ.σ.surjective ν'
  have h := τ.valMinAbs_sub (hbox z hzb) hx ν
  rw [hvz ν] at h
  have e : τ.map z (τ.σ ν) - τ.map x (τ.σ ν) = z' (τ.σ ν) - τ.map x (τ.σ ν) := by
    rw [← ZMod.coe_valMinAbs (τ.map z (τ.σ ν) - τ.map x (τ.σ ν)), h, ← ZMod.coe_valMinAbs (z' (τ.σ ν) - _)]
  exact sub_left_injective e

end GridMaps

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkLocal WalkBridge PartitionUnity RetainedUnit GridMaps

/-- **The converse of `inD_cubeMap`**: a cube of level at most `n + 1`, with its reference site and the site below
its centre in `X`, whose image belongs to `𝒟'`, has the level `n` and belongs to `𝒟`. -/
theorem inD_of_cubeMap (S S' : SeqDom) {n : ℕ} (hn : n < S.k) (hn' : n < S'.k) (hk : S'.k = S.k) (hL : S'.L = S.L)
    (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw) (hR4 : 4 ≤ S.R) (hR4' : 4 ≤ S'.R)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM}
    {hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR Set.univ)
    (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' Set.univ)
    {X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X)
    (hO : ∀ x ∈ X, S.ef x ∈ S.Ω (n + 1)) (hO' : ∀ x ∈ X, S'.ef (τ.map x) ∈ S'.Ω (n + 1))
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (q.1 : ℕ) ≤ n + 1)
    (href : refSite (N := SequenceAverages.N0 (walkSeq S n mw hmw hC)) S.L mw q.1 q.2 ∈ X)
    (hci : ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q ∈ X)
    (hq' : (toDomainsDirichlet _ hM' hR' hD').InD (τ.cubeMap (hM' := hM') (hR' := hR') hk q)) :
    (q.1 : ℕ) = n ∧ (toDomainsDirichlet _ hM hR hD).InD q := by
  have hcc := τ.ciSite_cubeMap (hM' := hM') (hR' := hR') hk hL rfl q hq href hci
  have h0 := ciSite_mem_enl (τ.cubeMap (hM' := hM') (hR' := hR') hk q) 0
  rw [hcc] at h0
  have hlev' : ((τ.cubeMap (hM' := hM') (hR' := hR') hk q).1 : ℕ) = n :=
    index_eq_of_near S' hn' mw hmw' hC' hD' hR4' _ hq' _ h0 (hO' _ hci)
      (by rw [dist_self]; exact (Lattices.sp_pos (k := S'.k) S'.Lpos n).le)
  have hlev : (q.1 : ℕ) = n := hlev'
  refine ⟨hlev, ?_⟩
  have hq0 := ciSite_mem_enl (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q 0
  have hd0 : @dist (Tor (ellT S.L S.mT)) _ (S.ef (show Site (SequenceAverages.N0 S) from
        ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q))
      (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) ≤
      (((0 : ℕ) : ℝ) + 1) * sM (walkSeq S n mw hmw hC) q.1 := hq0
  have hd : @dist (Tor (ellT S.L S.mT)) _ (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q))
      (S.ef (show Site (SequenceAverages.N0 S) from ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q)) ≤
      1 * sM (walkSeq S n mw hmw hC) n := by
    have e : sM (walkSeq S n mw hmw hC) (q.1 : ℕ) = sM (walkSeq S n mw hmw hC) n := congrArg _ hlev
    refine (dist_comm _ _).le.trans (hd0.trans (le_of_eq ?_))
    rw [e]; push_cast; ring
  refine inD_of_near S hn mw hmw hC hD _ hlev (ρ := 1) (hO _ hci) hd ?_
  have hmM : mw ≤ S.mM := hmw
  have h1 : (S.L ^ mw : ℕ) ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos hmM
  have h2 : 2 * (S.L ^ mw : ℕ) ≤ S.R * S.L ^ S.mM := by
    have := Nat.mul_le_mul_right (S.L ^ S.mM) hR4
    omega
  have h3 : ((2 * S.L ^ mw : ℕ) : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3 ⊢
  linarith

end WalkFamilies

namespace GridMaps

/-- The minimal representative of `-w` for a small `w`. -/
lemma vma_neg_of_small {N : ℕ} [NeZero N] (w : ZMod N) (h : 2 * |w.valMinAbs| < (N : ℤ)) :
    (-w).valMinAbs = -w.valMinAbs := by
  have e : -w = ((-w.valMinAbs : ℤ) : ZMod N) := by simp
  rw [e]
  rcases abs_cases w.valMinAbs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact Blocks.valMinAbs_intCast (by omega) (by omega)

/-- The minimal representative of a sum of small elements is the sum of theirs. -/
lemma vma_add_of_small {N : ℕ} [NeZero N] (u v : ZMod N) {A B : ℤ} (hu : |u.valMinAbs| ≤ A)
    (hv : |v.valMinAbs| ≤ B) (h : 2 * (A + B) < (N : ℤ)) : (u + v).valMinAbs = u.valMinAbs + v.valMinAbs := by
  have e : u + v = ((u.valMinAbs + v.valMinAbs : ℤ) : ZMod N) := by simp
  rw [e]
  obtain ⟨a1, a2⟩ := abs_le.1 hu
  obtain ⟨b1, b2⟩ := abs_le.1 hv
  exact Blocks.valMinAbs_intCast (by omega) (by omega)

/-- A nonzero term `if p then a² else 0` has `p` and `a ≠ 0`. -/
lemma ite_sq_ne_zero {p : Prop} {_ : Decidable p} {a : ℝ} (h : (if p then a ^ 2 else 0) ≠ 0) : p ∧ a ≠ 0 := by
  by_cases hp : p
  · simp only [hp, ite_true] at h
    exact ⟨hp, fun h0 => h (by rw [h0]; ring)⟩
  · simp only [hp, ite_false] at h
    exact absurd rfl h

end GridMaps

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkLocal WalkBridge PartitionUnity RetainedUnit GridMaps

/-- **A grid map carries `N²`**: `N'²(τx) = N²(x)` for `x ∈ X` with the box of the radius `2L^{m_M + n}` around `x`
in `X`, `8L^{m_M + n} < N₀`. The cubes of `𝒟` whose profiles do not vanish at `x` have the level `n` and correspond
to those of `𝒟'` at `τx` (`inD_cubeMap`, `inD_of_cubeMap`, `GridMap.cubeMap_preimage`), with the same profiles
(`GridMap.phi_map`). -/
theorem N2_map (S S' : SeqDom) {n : ℕ} (hn : n < S.k) (hn' : n < S'.k) (hk : S'.k = S.k) (hL : S'.L = S.L)
    (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw) (hR4 : 4 ≤ S.R) (hR4' : 4 ≤ S'.R)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM}
    {hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR Set.univ)
    (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' Set.univ)
    {X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X)
    (hO : ∀ x ∈ X, S.ef x ∈ S.Ω (n + 1)) (hO' : ∀ x ∈ X, S'.ef (τ.map x) ∈ S'.Ω (n + 1))
    {x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))} (hx : x ∈ X)
    (hbox : ∀ z, (∀ ν, |(z ν - x ν).valMinAbs| ≤ 2 * ((S.L ^ (mw + n) : ℕ) : ℤ)) → z ∈ X)
    (hsm : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S n mw hmw hC))
    (hsm' : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S' n mw hmw' hC')) :
    (toDomainsDirichlet _ hM' hR' hD').N2 (WalkBridge.lift _ (τ.map x)) =
      (toDomainsDirichlet _ hM hR hD).N2 (WalkBridge.lift _ x) := by
  have hLT : (walkSeq S' n mw hmw' hC').L = (walkSeq S n mw hmw hC).L := hL
  have hmT : (walkSeq S' n mw hmw' hC').mM = (walkSeq S n mw hmw hC).mM := rfl
  set P : ℤ := ((S.L ^ (mw + n) : ℕ) : ℤ) with hP
  have hP1 : (1 : ℤ) ≤ P := by
    have : 1 ≤ S.L ^ (mw + n) := Nat.one_le_pow _ _ S.Lpos
    simp only [hP]
    exact_mod_cast this
  have hsmZ : 8 * P < (SequenceAverages.N0 (walkSeq S n mw hmw hC) : ℤ) := by simp only [hP]; exact_mod_cast hsm
  have hsmZ' : 8 * P < (SequenceAverages.N0 (walkSeq S' n mw hmw' hC') : ℤ) := by simp only [hP]; exact_mod_cast hsm'
  -- the bounds of the enlarged cubes of level `n`
  have henl : ∀ {Tq : SeqDom} {hMq : 12 ≤ Tq.L ^ Tq.mM} {hRq : 12 * Tq.L ≤ Tq.R}
      (q : (WalkBridge.toScales Tq hMq hRq).Idx), Tq.L = S.L → Tq.mM = mw → (q.1 : ℕ) = n →
      ∀ z, z ∈ enl q 0 → ∀ ν, |(z ν - ciSite q ν).valMinAbs| ≤ P := by
    intro Tq hMq hRq q hTL hTm hlev z hz ν
    rw [mem_enl_iff_vma, hlev, hTL, hTm] at hz
    obtain ⟨h1, h2⟩ := hz ν
    simp only [zero_add, Nat.cast_one, one_mul] at h1 h2
    rw [← hP] at h1 h2
    rw [abs_le]
    constructor <;> omega
  -- a cube of `𝒟` whose profile does not vanish at `x`
  have near : ∀ q : (WalkBridge.toScales (walkSeq S n mw hmw hC) hM hR).Idx, (toDomainsDirichlet (walkSeq S n mw hmw hC) hM hR hD).InD q →
      (WalkBridge.toScales (walkSeq S n mw hmw hC) hM hR).φ q (WalkBridge.lift (walkSeq S n mw hmw hC) x) ≠ 0 → (q.1 : ℕ) = n ∧ enl q 0 ⊆ X := by
    intro q hq hφ
    have hxq := mem_enl_of_phi_ne q hφ
    have hlev : (q.1 : ℕ) = n := index_eq_of_near S hn mw hmw hC hD hR4 q hq x hxq (hO x hx)
      (by rw [dist_self]; exact (Lattices.sp_pos (k := S.k) S.Lpos n).le)
    refine ⟨hlev, fun z hz => hbox z fun ν => ?_⟩
    have hz1 := henl q rfl rfl hlev z hz ν
    have hx1 := henl q rfl rfl hlev x hxq ν
    have hx2 : |(-(x ν - ciSite q ν)).valMinAbs| ≤ P := by
      rw [vma_neg_of_small _ (by omega), abs_neg]; exact hx1
    have e : z ν - x ν = (z ν - ciSite q ν) + -(x ν - ciSite q ν) := by ring
    rw [e, vma_add_of_small _ _ hz1 hx2 (by omega)]
    exact (abs_add_le _ _).trans (by omega)
  symm
  unfold PartitionUnity.Domains.N2
  refine Finset.sum_bij_ne_zero (fun q _ _ => τ.cubeMap (hM' := hM') (hR' := hR') hk q)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · -- injectivity
    intro q₁ _ h₁ q₂ _ h₂ h
    obtain ⟨hq₁, hφ₁⟩ := ite_sq_ne_zero h₁
    obtain ⟨hq₂, hφ₂⟩ := ite_sq_ne_zero h₂
    obtain ⟨hl₁, hs₁⟩ := near q₁ hq₁ hφ₁
    obtain ⟨hl₂, hs₂⟩ := near q₂ hq₂ hφ₂
    exact τ.cubeMap_injOn hk hLT hmT (by omega) (by omega) (hs₁ (refSite_mem_enl q₁ 0)) (hs₁ (ciSite_mem_enl q₁ 0))
      (hs₂ (refSite_mem_enl q₂ 0)) (hs₂ (ciSite_mem_enl q₂ 0)) h
  · -- surjectivity
    intro q'' _ h''
    obtain ⟨hq'', hφ''⟩ := ite_sq_ne_zero h''
    have h0 := mem_enl_of_phi_ne q'' hφ''
    have hlev'' : (q''.1 : ℕ) = n := index_eq_of_near S' hn' mw hmw' hC' hD' hR4' q'' hq'' _ h0 (hO' x hx)
      (by rw [dist_self]; exact (Lattices.sp_pos (k := S'.k) S'.Lpos n).le)
    -- the site below the centre of `q''` is within `P` of `τx`
    have hc'' : ∀ ν, |(ciSite q'' ν - τ.map x ν).valMinAbs| ≤ (P.toNat : ℤ) := by
      intro ν
      have h1 := henl q'' hL rfl hlev'' _ h0 ν
      have e : ciSite q'' ν - τ.map x ν = -(τ.map x ν - ciSite q'' ν) := by ring
      rw [e, vma_neg_of_small _ (by omega), abs_neg, Int.toNat_of_nonneg (by omega)]
      exact h1
    obtain ⟨y, hyx, hyc⟩ := τ.box_image hx P.toNat
      (fun z hz => hbox z fun ν => (hz ν).trans (by rw [Int.toNat_of_nonneg (by omega)]; omega))
      (by have := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P by omega); omega) hc''
    rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ P by omega)] at hyx
    -- the sites within `P` of `y` lie in `X`
    have hboxy : ∀ z, (∀ ν, |(z ν - y ν).valMinAbs| ≤ P) → z ∈ X := fun z hz => hbox z fun ν => by
      have e : z ν - x ν = (z ν - y ν) + (y ν - x ν) := by ring
      have h1 := hz ν
      have h2 := hyx ν
      rw [e, vma_add_of_small _ _ h1 h2 (by omega)]
      exact (abs_add_le _ _).trans (by omega)
    have hy : y ∈ X := hboxy y fun ν => by rw [sub_self, ZMod.valMinAbs_zero, abs_zero]; omega
    obtain ⟨q, hqq, hcq⟩ := τ.cubeMap_preimage hk hLT hmT q'' (by omega) hy hyc
      (fun z hz => hboxy z fun ν => by
        have := hz ν
        rwa [show (((walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (q''.1 : ℕ)) : ℕ) : ℤ) = P by rw [hlev'']; rfl] at this)
    have hlev : (q.1 : ℕ) = n := by
      have := congrArg (fun p : (WalkBridge.toScales (walkSeq S' n mw hmw' hC') hM' hR').Idx => (p.1 : ℕ)) hqq
      exact this.trans hlev''
    have hsubq : enl q 0 ⊆ X := fun z hz => hboxy z fun ν => by
      have := henl q rfl rfl hlev z hz ν
      rwa [hcq] at this
    have href := hsubq (refSite_mem_enl q 0)
    have hci : ciSite q ∈ X := by rw [hcq]; exact hy
    have hInD := (inD_of_cubeMap S S' hn hn' hk hL mw hmw hmw' hC hC' hR4 hR4' hD hD' τ hO hO' q (by omega) href hci
      (by rw [hqq]; exact hq'')).2
    have hφ : (WalkBridge.toScales (walkSeq S n mw hmw hC) hM hR).φ q (WalkBridge.lift (walkSeq S n mw hmw hC) x) ≠ 0 := by
      rw [← τ.phi_map hk hLT hmT q (by omega) href hci hx, hqq]
      exact hφ''
    refine ⟨q, Finset.mem_univ _, ?_, hqq⟩
    simp only [hInD, ite_true]
    exact pow_ne_zero 2 hφ
  · -- the terms agree
    intro q _ h
    obtain ⟨hq, hφ⟩ := ite_sq_ne_zero h
    obtain ⟨hl, hs⟩ := near q hq hφ
    have hq' := (inD_cubeMap S S' hn hn' hk hL mw hmw hmw' hC hC' hR4 hR4' hD hD' τ hO hO' q hq hs).2
    simp only [hq, hq', ite_true]
    rw [τ.phi_map hk hLT hmT q (by omega) (hs (refSite_mem_enl q 0))
      (hs (ciSite_mem_enl q 0)) hx]


/-- **A grid map carries the partition of unity**: `h'_{τ□}(τx) = h_□(x)` for a cube of level at most `n + 1` with
its reference site and the site below its centre in `X`, and `x ∈ X` as in `N2_map`. -/
theorem hpu_map (S S' : SeqDom) {n : ℕ} (hn : n < S.k) (hn' : n < S'.k) (hk : S'.k = S.k) (hL : S'.L = S.L)
    (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw) (hR4 : 4 ≤ S.R) (hR4' : 4 ≤ S'.R)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM}
    {hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR Set.univ)
    (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' Set.univ)
    {X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X)
    (hO : ∀ x ∈ X, S.ef x ∈ S.Ω (n + 1)) (hO' : ∀ x ∈ X, S'.ef (τ.map x) ∈ S'.Ω (n + 1))
    {x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))} (hx : x ∈ X)
    (hbox : ∀ z, (∀ ν, |(z ν - x ν).valMinAbs| ≤ 2 * ((S.L ^ (mw + n) : ℕ) : ℤ)) → z ∈ X)
    (hsm : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S n mw hmw hC))
    (hsm' : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S' n mw hmw' hC'))
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (q.1 : ℕ) ≤ n + 1)
    (href : refSite (N := SequenceAverages.N0 (walkSeq S n mw hmw hC)) S.L mw q.1 q.2 ∈ X)
    (hci : ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q ∈ X) :
    (toDomainsDirichlet _ hM' hR' hD').hpu (τ.cubeMap (hM' := hM') (hR' := hR') hk q)
        (WalkBridge.lift _ (τ.map x)) =
      (toDomainsDirichlet _ hM hR hD).hpu q (WalkBridge.lift _ x) := by
  have hN := N2_map S S' hn hn' hk hL mw hmw hmw' hC hC' hR4 hR4' hD hD' τ hO hO' hx hbox hsm hsm'
  have hφ := τ.phi_map (hM' := hM') (hR' := hR') hk hL rfl q hq href hci hx
  unfold PartitionUnity.Domains.hpu
  rw [hN, hφ]
  by_cases h0 : (WalkBridge.toScales (walkSeq S n mw hmw hC) hM hR).φ q (WalkBridge.lift _ x) = 0
  · simp only [h0, zero_div, ite_self]
  · -- the membership in `𝒟` is carried
    have hxq := mem_enl_of_phi_ne q h0
    set P : ℤ := ((S.L ^ (mw + n) : ℕ) : ℤ) with hP
    have hsmZ : 8 * P < (SequenceAverages.N0 (walkSeq S n mw hmw hC) : ℤ) := by simp only [hP]; exact_mod_cast hsm
    have hiff : (toDomainsDirichlet _ hM' hR' hD').InD (τ.cubeMap (hM' := hM') (hR' := hR') hk q) ↔
        (toDomainsDirichlet _ hM hR hD).InD q := by
      refine ⟨fun h => (inD_of_cubeMap S S' hn hn' hk hL mw hmw hmw' hC hC' hR4 hR4' hD hD' τ hO hO' q hq href hci
        h).2, fun h => ?_⟩
      have hlev : (q.1 : ℕ) = n := index_eq_of_near S hn mw hmw hC hD hR4 q h x hxq (hO x hx)
        (by rw [dist_self]; exact (Lattices.sp_pos (k := S.k) S.Lpos n).le)
      -- the bounds of `□̃⁰`
      have henl : ∀ z, z ∈ enl q 0 → ∀ ν, |(z ν - ciSite q ν).valMinAbs| ≤ P := by
        intro z hz ν
        rw [mem_enl_iff_vma, hlev, show (walkSeq S n mw hmw hC).L = S.L from rfl,
          show (walkSeq S n mw hmw hC).mM = mw from rfl] at hz
        obtain ⟨h1, h2⟩ := hz ν
        simp only [zero_add, Nat.cast_one, one_mul] at h1 h2
        rw [← hP] at h1 h2
        rw [abs_le]
        constructor <;> omega
      have hsub : enl q 0 ⊆ X := fun z hz => hbox z fun ν => by
        have hz1 := henl z hz ν
        have hx1 := henl x hxq ν
        have hx2 : |(-(x ν - ciSite q ν)).valMinAbs| ≤ P := by
          rw [vma_neg_of_small _ (by omega), abs_neg]; exact hx1
        have e : z ν - x ν = (z ν - ciSite q ν) + -(x ν - ciSite q ν) := by ring
        rw [e, vma_add_of_small _ _ hz1 hx2 (by omega)]
        exact (abs_add_le _ _).trans (by omega)
      exact (inD_cubeMap S S' hn hn' hk hL mw hmw hmw' hC hC' hR4 hR4' hD hD' τ hO hO' q h hsub).2
    by_cases hI : (toDomainsDirichlet _ hM hR hD).InD q
    · simp only [hI, hiff.2 hI, ite_true]
    · have hI' : ¬ (toDomainsDirichlet _ hM' hR' hD').InD (τ.cubeMap (hM' := hM') (hR' := hR') hk q) :=
        fun h => hI (hiff.1 h)
      simp only [hI, hI', ite_false]

end WalkFamilies
end CoreLean
