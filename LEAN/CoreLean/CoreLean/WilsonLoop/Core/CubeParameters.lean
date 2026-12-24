module

public import CoreLean.WilsonLoop.Core.CubeGridTorus
public import CoreLean.WilsonLoop.Core.WallConnectedSets
public import CoreLean.WilsonLoop.Core.WalkParameters

@[expose] public section

/-!
# The parameters of the cubes meeting `X⁺(ω)` — `eq:parameter-walks` for `π_{n+1}`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the remark after
`lem:walk-expansion-parameters`) uses, in the proof of `lem:determinant-polymers`, operators with
parameters attached to the cubes `Δ` of the grid `π_{n+1}` (of side `LMa_n`): a walk `ω` carries
the product `s_ω` of the parameters of the cubes which meet `X⁺(ω)`, the set of the points within
the distance `a_n` of `X(ω)`.  It states that `lem:walk-expansion-parameters`, hence
`eq:parameter-walks` `|s_ω| ≤ e^{16κ₁}e^{δd_ω(y, y')/2}`, "holds for these parameters with the
same proofs".

This file defines these parameters for any grid `g` of cubes of the fine lattice and any distance
`ρ`, and proves `eq:parameter-walks` for them by the count of `lem:parameter-walks` applied
directly to the cubes of `g`: the cubes of `g` meeting `X⁺(ω)` are the cubes meeting the chain of
the `ρ`-neighbourhoods of the enlarged cubes `□̃_l^{r_l + 9}` of the walk, sets of the side at most
`(20 + 2R_W)M_wa_n + 2ρa_0` (`M_w a_n = sM T n`, the side of the cubes of the walks), whose chain
distance is at most that of the enlarged cubes.

## Main definitions

* `WalkFamilies.RWalk.plusCubes g ρ ω`: the cubes of `g` which meet `X⁺(ω)`, the sites within the
  `ℓ^∞`-distance `ρ` of `X(ω)`.
* `cubeParam g ρ Y_c s ω`: the parameter `s_ω` of `eq:parameter-operator`, the product of the
  `s(Δ)` over these cubes outside the centre `Y_c`.
* `WalkFamilies.RWalk.plusChain ω ρ h`: the `ρ`-neighbourhoods of the enlarged cubes of `ω`, as
  sets of the torus translated by `h`.

## Main statements

* `cubeParam_eq_one`, `cubeParam_congr`, `analyticAt_cubeParam`: `lem:walk-expansion-parameters`
  (iii), and the parameter as a polynomial in the `s(Δ)`.
* `norm_cubeParam_le_of_side`: `eq:parameter-walks` for a grid `g` of side `s` and a distance `ρ`
  with `4((20 + 2R_W)M_wa_n + 2ρa_0) < s a_0` and `2¹⁴κ₁a_n ≤ δ s a_0`.
* `norm_cubeParam_le`: `eq:parameter-walks` for the cubes of `π_{n+1}` and `ρ = a_n / a_0`, with
  `δL^m ≥ 2¹⁴κ₁` where `L^m = LM`.
* `norm_cubeParam_mul_exp_le`: its form in the proof of `lem:walk-expansion-parameters`(i).
* `WalkFamilies.RWalk.isConn_plusCubes`: the cubes of `g` meeting `X⁺(ω)` form a connected union
  (the proof of `lem:determinant-polymers`(i)), from the connectedness of the enlarged cubes
  (`WalkFamilies.isConn_enl`) and of `X(ω)` (`WalkFamilies.RWalk.isConn_X`).
* `WalkFamilies.RWalk.plusCubes_subset_of_cubeParam_ne_zero`: a walk with a nonvanishing parameter
  has the cubes meeting `X⁺(ω)` among those on which the parameters do not vanish.

## References

* Core, `lem:parameter-walks`, `eq:parameter-walks`, `def:parameter-operators`,
  `eq:parameter-operator`, `lem:walk-expansion-parameters` and the remark after it.
-/

open Finset

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
  {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD} {RW : ℕ}

open Classical in
/-- **The cubes of a grid which meet `X⁺(ω)`** (Core, the remark after
`lem:walk-expansion-parameters`): the cubes of `g` which contain a site of the fine lattice within
the `ℓ^∞`-distance `ρ` of `X(ω)` (`CubeGrid.meeting`, `siteNbhd`).  For the step, `g = π_{n+1}` and
`ρ = a_n / a_0`. -/
def RWalk.plusCubes (g : CoreLean.WilsonLoop.CubeGrid (SequenceAverages.N0 T)) (ρ : ℕ)
    (ω : RWalk hD RW) : Finset g.Idx :=
  g.meeting (CoreLean.WilsonLoop.siteNbhd {x | x ∈ ω.X} ρ)

/-- **The `ρ`-neighbourhoods of the enlarged cubes `□̃_l^{r_l+9}` of a walk** as sets of points of
the torus, translated by `h` (empty after the last cube): the chain of sets of `ParamWalks.dω`
whose cubes are those meeting `X⁺(ω)` (the proof of `norm_cubeParam_le_of_side`). -/
def RWalk.plusChain (ω : RWalk hD RW) (ρ : ℕ) (h : Tor (ellT T.L T.mT)) :
    ℕ → Set (Tor (ellT T.L T.mT)) :=
  fun l ↦ if hl : l < ω.cubes.length then
    (fun x ↦ T.ef x + h) ''
      {x | ∃ x₀ ∈ enl (ω.cubes[l]).1 ((ω.cubes[l]).2 + 9), Blocks.dinf x x₀ ≤ ρ} else ∅

/-- The enlarged cubes lie in their neighbourhoods. -/
theorem RWalk.cubeChain_subset_plusChain (ω : RWalk hD RW) (ρ : ℕ) (h : Tor (ellT T.L T.mT))
    (l : ℕ) : ω.cubeChain h l ⊆ ω.plusChain ρ h l := by
  unfold RWalk.cubeChain RWalk.plusChain
  split_ifs
  · exact Set.image_mono fun x hx ↦ ⟨x, hx, by simp [Blocks.dinf_self]⟩
  · exact le_rfl

/-- **The `ρ`-neighbourhoods of the enlarged cubes have sides at most
`(20 + 2R_W)M_wa_n + 2ρa_0`** if the old sequence has no domain `Ω_{n+1}`
(`dist_ef_le_of_mem_enl`). -/
theorem RWalk.norm_sub_le_of_mem_plusChain {n : ℕ} (hn : T.Ω (n + 1) = ∅) (ω : RWalk hD RW)
    {ρ : ℕ} {h : Tor (ellT T.L T.mT)} {l : ℕ} {z z' : Tor (ellT T.L T.mT)}
    (hz : z ∈ ω.plusChain ρ h l) (hz' : z' ∈ ω.plusChain ρ h l) (ν : Fin 4) :
    ‖z ν - z' ν‖ ≤ (20 + 2 * RW) * sM T n + 2 * ρ * eta T.L T.k := by
  unfold RWalk.plusChain at hz hz'
  split_ifs at hz hz' with hl
  · obtain ⟨u, ⟨u₀, hu₀, hu⟩, rfl⟩ := hz
    obtain ⟨u', ⟨u₀', hu₀', hu'⟩, rfl⟩ := hz'
    have hd : ∀ v w : Site (SequenceAverages.N0 T),
        ‖T.ef v - T.ef w‖ = Blocks.dinf v w * eta T.L T.k :=
      norm_emb_sub T.Lpos (SequenceAverages.N0_eq T)
    have he := eta_pos (k := T.k) T.Lpos
    have h₀ := dist_ef_le_of_mem_enl hn ω (List.getElem_mem hl) hu₀ hu₀'
    rw [dist_eq_norm] at h₀
    have hu₁ : ‖T.ef u - T.ef u₀‖ ≤ ρ * eta T.L T.k := by
      rw [hd]; gcongr
    have hu₁' : ‖T.ef u₀' - T.ef u'‖ ≤ ρ * eta T.L T.k := by
      rw [hd, Blocks.dinf_comm]; gcongr
    dsimp only
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub, ← Pi.sub_apply]
    have t₀ := norm_le_pi_norm (T.ef u - T.ef u') ν
    have t₁ := norm_sub_le_norm_sub_add_norm_sub (T.ef u) (T.ef u₀') (T.ef u')
    have t₂ := norm_sub_le_norm_sub_add_norm_sub (T.ef u) (T.ef u₀) (T.ef u₀')
    linarith
  · exact absurd hz (Set.notMem_empty _)

end CoreLean.WalkFamilies

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
  {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD} {RW : ℕ}
  (g : CubeGrid (SequenceAverages.N0 T)) (ρ : ℕ)

/-- **The parameter `s_ω`** of a walk (Core, `eq:parameter-operator`, with the parameters of the
cubes of `π_{n+1}` of the remark after `lem:walk-expansion-parameters`): the product of the
parameters `s(Δ)` of the cubes `Δ` of `g` outside the centre `Y_c` which meet `X⁺(ω)`
(`RWalk.plusCubes`). -/
def cubeParam (Yc : Finset g.Idx) (s : g.Idx → ℂ) (ω : RWalk hD RW) : ℂ :=
  ∏ Δ ∈ ω.plusCubes g ρ \ Yc, s Δ

/-- **The parameter is `1` at the parameters `1` outside the centre** (Core,
`lem:walk-expansion-parameters`(iii)). -/
theorem cubeParam_eq_one {Yc : Finset g.Idx} {s : g.Idx → ℂ} (hs : ∀ Δ ∉ Yc, s Δ = 1)
    (ω : RWalk hD RW) : cubeParam g ρ Yc s ω = 1 :=
  prod_eq_one fun Δ hΔ ↦ hs Δ (mem_sdiff.1 hΔ).2

/-- The parameter does not read the parameters of the centre. -/
theorem cubeParam_congr {Yc : Finset g.Idx} {s s' : g.Idx → ℂ} (h : ∀ Δ ∉ Yc, s Δ = s' Δ)
    (ω : RWalk hD RW) : cubeParam g ρ Yc s ω = cubeParam g ρ Yc s' ω :=
  prod_congr rfl fun Δ hΔ ↦ h Δ (mem_sdiff.1 hΔ).2

/-- **The parameter of a walk is a polynomial in the parameters of the cubes** (Core, the proof of
`lem:walk-expansion-parameters`(ii): "each term is the product of a monomial in the numbers
`s(Δ)`"): if every `s(Δ)` is analytic in `x`, so is `s_ω`. -/
theorem analyticAt_cubeParam {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Yc : Finset g.Idx} {s : X → g.Idx → ℂ} {x : X} (hs : ∀ Δ, AnalyticAt ℂ (fun x ↦ s x Δ) x)
    (ω : RWalk hD RW) : AnalyticAt ℂ (fun x ↦ cubeParam g ρ Yc (s x) ω) x :=
  Finset.analyticAt_fun_prod _ fun Δ _ ↦ hs Δ

/-! ### The cubes carrying the parameter of a walk -/

/-- **A cube containing a site within `ρ` of `X(ω)` meets `X⁺(ω)`.** -/
theorem _root_.CoreLean.WalkFamilies.RWalk.cubeOf_mem_plusCubes {ω : RWalk hD RW}
    {x z : Site (SequenceAverages.N0 T)} (hx : x ∈ ω.X) (hz : Blocks.dinf z x ≤ ρ) :
    g.cubeOf z ∈ ω.plusCubes g ρ :=
  CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨z, mem_siteNbhd.2 ⟨x, by simpa using hx, hz⟩, rfl⟩

/-- **A walk with a nonvanishing parameter has its cubes in `Y_c ∪ σ`** (Core, the remark after
`lem:walk-expansion-parameters`: "a term with a nonvanishing parameter has `X⁺(ω) ⊂ Y(σ)`"): if the
parameters `s` vanish outside `Y_c ∪ σ` and `s_ω ≠ 0`, every cube meeting `X⁺(ω)` lies in
`Y_c ∪ σ`. -/
theorem _root_.CoreLean.WalkFamilies.RWalk.plusCubes_subset_of_cubeParam_ne_zero
    {Yc σ : Finset g.Idx} {s : g.Idx → ℂ} (hs : ∀ Δ ∉ Yc, Δ ∉ σ → s Δ = 0) (ω : RWalk hD RW)
    (h : cubeParam g ρ Yc s ω ≠ 0) : ω.plusCubes g ρ ⊆ Yc ∪ σ := fun Δ hΔ ↦ by
  by_contra hne
  rw [mem_union, not_or] at hne
  exact h (prod_eq_zero (mem_sdiff.2 ⟨hΔ, hne.1⟩) (hs _ hne.1 hne.2))

open Classical in
/-- **The sites of an enlarged cube form a connected set** (Core, `def:walk-cubes`(i): `□̃^r` is
a closed cube about the centre of `□`, a product of intervals): the sites of `□̃^r` are
those whose lift about the centre of `□` lies in a box (`WalkLocal.mem_tcube_iff`), and a box of
sites about a site is connected (`isConn_valMinAbs_box`). -/
theorem _root_.CoreLean.WalkFamilies.isConn_enl (q : Cube T hM hR) (r : ℕ) :
    Cubes.IsConn {x | x ∈ enl q r} := by
  set s : ℤ := ((r + 1 : ℕ) : ℤ) * ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ)
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le (by omega)
    (by exact_mod_cast Nat.one_le_pow _ _ T.Lpos)
  convert isConn_valMinAbs_box
    (fun ν ↦ ((WalkLocal.cubeCI hM hR q ν : ℤ) : ZMod (SequenceAverages.N0 T)))
    (A := fun _ ↦ -s + 1) (B := fun _ ↦ s) (fun _ ↦ by omega) (fun _ ↦ by omega) using 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  rw [enl, WalkLocal.mem_tcube_iff]
  simp only [Blocks.Box, Set.mem_ofPred_eq, WalkLocal.liftZ]
  refine forall_congr' fun ν ↦ ?_
  have hs' : s = (r + 1) * (T.L : ℤ) ^ (T.mM + (q.1 : ℕ)) := by simp [s]
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

open Classical in
/-- **`X(ω)` is connected** through nearest-neighbour steps (Core, the proof of
`lem:determinant-polymers`(i), where the cubes meeting `X⁺(ω)` are taken to form a connected
union): its enlarged cubes `□̃_l^{r_l+9}` are connected (`WalkFamilies.isConn_enl`) and consecutive
ones meet, since `□̃_l^{r_l+4}` and `□̃_{l+1}^{r_{l+1}+4}` do (`RWalk.chain`). -/
theorem _root_.CoreLean.WalkFamilies.RWalk.isConn_X (ω : RWalk hD RW) :
    Cubes.IsConn {x | x ∈ ω.X} := by
  have h : ({x | x ∈ ω.X} : Finset (Site (SequenceAverages.N0 T))) =
      ω.cubes.toFinset.biUnion fun c ↦ {x | x ∈ enl c.1 (c.2 + 9)} := by
    ext x
    simp [RWalk.X]
  rw [h]
  refine Cubes.isConn_biUnion_of_isChain ω.ne (fun c _ ↦ isConn_enl c.1 (c.2 + 9))
    (ω.chain.imp ?_)
  rintro a b ⟨x, hxa, hxb⟩
  exact ⟨x, by simpa using ⟨enl_mono _ (by omega) hxa, enl_mono _ (by omega) hxb⟩⟩

/-- **The cubes meeting `X⁺(ω)` form a connected union** (Core, the proof of
`lem:determinant-polymers`(i): "the cubes of `π_{n+1}` which meet `X⁺(ω)` form a connected
union"), for any grid `g` of the fine lattice and any distance `ρ`: `X⁺(ω)` is the neighbourhood
of the connected set `X(ω)` (`RWalk.isConn_X`, `Cubes.IsConn.siteNbhd`), and the cubes meeting a
connected set of sites form a connected union (`CubeGrid.isConn_meeting`).

The Core works in the continuum, where a cube could meet `X⁺(ω)` in a face only, and shows that
the faces of `X⁺(ω)` avoid the hyperplanes of the faces of `π_{n+1}`.  Here `X⁺(ω)` is a set of
fine sites and a cube meets it if it contains one of them, so that no such argument is needed and
the grid and the distance are arbitrary. -/
theorem _root_.CoreLean.WalkFamilies.RWalk.isConn_plusCubes (ω : RWalk hD RW) :
    Cubes.IsConn (ω.plusCubes g ρ) :=
  g.isConn_meeting (ω.isConn_X.siteNbhd ρ)

open scoped Classical in
/-- **`eq:parameter-walks` for the parameters of the cubes of a grid meeting `X⁺(ω)`** (Core,
`lem:parameter-walks`, and the remark after `lem:walk-expansion-parameters`), for any grid `g` of
the fine lattice of side `s` (in units of `a_0`) and any distance `ρ`: if the old sequence has no
domain `Ω_{n+1}`, the sides `(20 + 2R_W)M_wa_n + 2ρa_0` of the `ρ`-neighbourhoods of the enlarged
cubes of the walks are less than a quarter of the side `s a_0`, `κ₁ ≥ 0`, `δ > 0` with
`2¹⁴κ₁a_n ≤ δ s a_0`, and `|s(Δ)| ≤ e^{κ₁}` for the cubes outside the centre `Y_c`, then
`Π_{Δ ∉ Y_c, Δ ∩ X⁺(ω) ≠ ∅} |s(Δ)| ≤ e^{16κ₁} e^{δd_ω(y, y')/2}`.

The proof is upstream's `ParamWalks.parameter_walks` for the grid `g` of the torus
(`CubeGrid.toParamGrid`), the rate `δ/a_n` and the chain of the `ρ`-neighbourhoods of the
enlarged cubes (`RWalk.plusChain`), whose chain distance is at most that of the enlarged cubes, at
most `a_n d_ω(y, y')` (`toReal_dω_le`). -/
theorem norm_cubeParam_le_of_side {n : ℕ} (hn : T.Ω (n + 1) = ∅)
    (hg : 4 * ((20 + 2 * RW) * sM T n + 2 * ρ * eta T.L T.k) < g.side * eta T.L T.k)
    {Yc : Finset g.Idx} {s : g.Idx → ℂ} {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hδg : 2 ^ 14 * κ * sp T.L T.k n ≤ δ * (g.side * eta T.L T.k))
    (hs : ∀ Δ ∉ Yc, ‖s Δ‖ ≤ Real.exp κ) (ω : RWalk hD RW) (y y' : Site (SequenceAverages.N0 T)) :
    ‖cubeParam g ρ Yc s ω‖ ≤ Real.exp (16 * κ) * Real.exp (δ / 2 * ω.dist y y') := by
  set G := g.toParamGrid T.Lpos (SequenceAverages.N0_eq T)
  set a := sp T.L T.k n
  have ha : 0 < a := Lattices.sp_pos T.Lpos n
  have hε : 0 ≤ (20 + 2 * RW) * sM T n + 2 * ρ * eta T.L T.k := by
    have := sM_pos (S := T) n
    have := eta_pos (k := T.k) T.Lpos
    positivity
  have hlen : 0 < ω.cubes.length := List.length_pos_of_ne_nil ω.ne
  set C := ω.plusChain ρ G.halfShift
  set m' := ω.cubes.length - 1
  have hC : ∀ l ≤ m', ∀ z ∈ C l, ∀ z' ∈ C l, ∀ ν,
      ‖z ν - z' ν‖ ≤ (20 + 2 * RW) * sM T n + 2 * ρ * eta T.L T.k :=
    fun _ _ _ hz _ hz' ν ↦ ω.norm_sub_le_of_mem_plusChain hn hz hz' ν
  have hsub : ∀ l ≤ m', ω.cubeChain G.halfShift l ⊆ C l :=
    fun l _ ↦ ω.cubeChain_subset_plusChain ρ _ l
  have hne₀ : ∀ l ≤ m', (ω.cubeChain G.halfShift l).Nonempty := fun l hl ↦ by
    have hl' : l < ω.cubes.length := by omega
    simp only [RWalk.cubeChain, hl', ↓reduceDIte, Set.image_nonempty]
    exact exists_mem_enl hD (ω.mem _ (List.getElem_mem hl')).1 _
  have hfin := (ParamWalks.count_le (wdist (DomainData.flat _)) (dist1_le_wdist _)
    (wdist_ne_top _) G.toSys _ m' hε hg
    (fun l hl z hz z' hz' ↦ hC l hl z (hsub l hl hz) z' (hsub l hl hz')) hne₀
    (T.ef y + G.halfShift) (T.ef y' + G.halfShift)).1
  have hpw := ParamWalks.parameter_walks (wdist (DomainData.flat _)) (dist1_le_wdist _)
    (wdist_ne_top _) G.toSys C m' hε hg hC
    (fun l hl ↦ (hne₀ l hl).mono (hsub l hl)) (T.ef y + G.halfShift) (T.ef y' + G.halfShift)
    (ω.plusCubes g ρ \ Yc) s hκ (div_pos hδ ha)
    (by
      change 2 ^ 14 * κ ≤ δ / a * G.M
      rw [CubeGrid.toParamGrid_M, div_mul_eq_mul_div, le_div_iff₀ ha]; exact hδg)
    fun c hc ↦ hs c (mem_sdiff.1 hc).2
  -- every cube of `g` meeting `X⁺(ω)` meets the chain
  have hmem : ∀ c ∈ ω.plusCubes g ρ \ Yc, ∃ z ∈ ParamWalks.Xω C m', G.idx z = c := by
    intro c hc
    obtain ⟨x', hx', rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 (mem_sdiff.1 hc).1
    obtain ⟨x, hx, hxx'⟩ := mem_siteNbhd.1 hx'
    have hx : x ∈ ω.X := by simpa using hx
    obtain ⟨cc, hcc, hxcc⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hcc
    refine ⟨T.ef x' + G.halfShift, ⟨l, by omega, ?_⟩, g.idx_emb_add_halfShift _ _ x'⟩
    simp only [C, RWalk.plusChain, hl, ↓reduceDIte]
    exact ⟨x', ⟨x, hxcc, hxx'⟩, rfl⟩
  rw [cubeParam, norm_prod]
  refine ((prod_filter_of_ne fun c hc _ ↦ hmem c hc).symm.trans_le hpw).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le)
  calc δ / a / 2 * (ParamWalks.dω _ C m' _ _).toReal ≤ δ / a / 2 * (a * ω.dist y y') :=
        mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono hfin
          (ParamWalks.dω_anti _ hsub _ _)).trans (toReal_dω_le hn ω _ y y')) (by positivity)
    _ = δ / 2 * ω.dist y y' := by field_simp

/-- **`eq:parameter-walks` for the parameters of the cubes of `π_{n+1}` meeting `X⁺(ω)`** (Core,
`lem:parameter-walks` and the remark after `lem:walk-expansion-parameters`: the lemma "holds for
these parameters with the same proofs"): in the setting of `def:parameter-operators`(i) at the
exponent `m` of `L^m` (`ParamSetting`; `L^m = LM` in the Core's notation), for a grid `g` of cubes
of the side `L^m a_n = L^{m + n} a_0`, the distance `ρ = a_n / a_0 = L^n` of `X⁺(ω)`, `κ₁ ≥ 0`,
`δ > 0` with `δL^m ≥ 2¹⁴κ₁`, and `|s(Δ)| ≤ e^{κ₁}` for the cubes outside the centre `Y_c`,
`Π_{Δ ∉ Y_c, Δ ∩ X⁺(ω) ≠ ∅} |s(Δ)| ≤ e^{16κ₁} e^{δd_ω(y, y')/2}`.

The hypothesis `δL^m ≥ 2¹⁴κ₁` is weaker than the Core's `δM ≥ 2¹⁴κ₁`, as `L^m = LM ≥ M`, so the
statement is stronger than the Core's.  The Core's reduction to the cubes of `π_n` reaches only
`δM`; the proof is instead the direct count on the cubes of `π_{n+1}`
(`norm_cubeParam_le_of_side`): the `a_n`-neighbourhoods of the enlarged cubes of the walks have
sides at most `((20 + 2R_W)M_w + 2)a_n ≤ (L^m / 28 + 2)a_n`, less than `L^m a_n / 4`. -/
theorem norm_cubeParam_le {m n : ℕ} (hP : ParamSetting T RW m n) (hside : g.side = T.L ^ (m + n))
    (hρ : ρ = T.L ^ n) {Yc : Finset g.Idx} {s : g.Idx → ℂ} {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hδM : 2 ^ 14 * κ ≤ δ * (T.L : ℝ) ^ m) (hs : ∀ Δ ∉ Yc, ‖s Δ‖ ≤ Real.exp κ) (ω : RWalk hD RW)
    (y y' : Site (SequenceAverages.N0 T)) :
    ‖cubeParam g ρ Yc s ω‖ ≤ Real.exp (16 * κ) * Real.exp (δ / 2 * ω.dist y y') := by
  have he := eta_pos (k := T.k) T.Lpos
  have han : 0 < (T.L : ℝ) ^ n * eta T.L T.k := by have := T.Lpos; positivity
  have hside' : (g.side : ℝ) * eta T.L T.k = (T.L : ℝ) ^ m * ((T.L : ℝ) ^ n * eta T.L T.k) := by
    rw [hside]; push_cast; ring
  refine norm_cubeParam_le_of_side g ρ hP.top ?_ hκ hδ ?_ hs ω y y'
  · -- `4((20 + 2R_W)L^{m_M} + 2) < L^m`, from `(20 + 2R_W)L L^{m_M} ≤ L^m` and `L ≥ 28`
    have h1 : ((20 + 2 * RW) * T.L * T.L ^ T.mM : ℝ) ≤ (T.L : ℝ) ^ m := by
      exact_mod_cast hP.blockSize
    have h2 : (28 : ℝ) ≤ T.L := by exact_mod_cast hP.L_ge
    have hA : (20 : ℝ) ≤ (20 + 2 * RW) * (T.L : ℝ) ^ T.mM := by
      have : (1 : ℝ) ≤ (T.L : ℝ) ^ T.mM := one_le_pow₀ (by linarith)
      nlinarith
    have h3 : 4 * ((20 + 2 * RW) * (T.L : ℝ) ^ T.mM + 2) < (T.L : ℝ) ^ m := by nlinarith
    rw [hside', hρ]
    simp only [sM, sp]
    push_cast
    nlinarith
  · rw [hside']
    simp only [sp]
    nlinarith

/-- **The parameter of a walk against the decay along the walk** (Core, `eq:parameter-walks`, as
the proof of `lem:walk-expansion-parameters`(i) uses it), for the parameters of the cubes of
`π_{n+1}` meeting `X⁺(ω)`: `|s_ω|e^{-δd_ω(y, y')} ≤ e^{16κ₁}e^{-δd(y, y')/2}`
(`norm_cubeParam_le`, `WalkFamilies.RWalk.mul_exp_neg_dist_le_of_le`). -/
theorem norm_cubeParam_mul_exp_le {m n : ℕ} (hP : ParamSetting T RW m n)
    (hside : g.side = T.L ^ (m + n)) (hρ : ρ = T.L ^ n) {Yc : Finset g.Idx} {s : g.Idx → ℂ}
    {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδM : 2 ^ 14 * κ ≤ δ * (T.L : ℝ) ^ m)
    (hs : ∀ Δ ∉ Yc, ‖s Δ‖ ≤ Real.exp κ) (ω : RWalk hD RW) (y y' : Site (SequenceAverages.N0 T)) :
    ‖cubeParam g ρ Yc s ω‖ * Real.exp (-(δ * ω.dist y y')) ≤
      Real.exp (16 * κ) * Real.exp (-(δ / 2 * T.dF y y')) :=
  ω.mul_exp_neg_dist_le_of_le (Real.exp_pos _).le hδ.le
    (norm_cubeParam_le g ρ hP hside hρ hκ hδ hδM hs ω y y')

end CoreLean.WilsonLoop
