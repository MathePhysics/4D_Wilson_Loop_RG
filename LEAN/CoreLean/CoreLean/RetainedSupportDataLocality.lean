module

public import CoreLean.RetainedSupportDataDescent
public import CoreLean.RetainedCriticalRegularData

@[expose] public section

/-! The data plaquette of a supported field reads only the supported layer bonds. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge WalkLocal
  LatticePaths RelativeAverage BlockPaths RetainedInteriorParentChain AxialReference SFBounds
  RetainedInteriorStraddling BlockFormDirichlet LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- The lower averaging cube of an endpoint near a positive-scale data
plaquette lies in the wide support. -/
theorem retained_support_data_child_on_region (S : SeqDom) {W : Set (Torus[S])} (hW : S.IsWide W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {n : ℕ} (hn : n < S.k) (y : Level[S, n + 1])
    {q : Torus[S]} (hq : q ∈ S.Ω (n + 1))
    (hNear : dist (levelPoint S (n + 1) y) q ≤ sp S.L S.k (n + 1)) (x : Level[S, n])
    (hx : Bm (up (hS S) S.mT S.k n y) (hS S) x) : levelPoint S n x ∈ W := by
  let z := up (hS S) S.mT S.k n y
  let d := rep z (hS S) x
  have he : ofs z d = x := StraightExtension.ofs_rep _ _ _
  have hCell := child_mem_parent_cell S hn y d hx
  change levelPoint S n (ofs z d) ∈ Δ S.L S.k S.mT (n + 1) (levelPoint S (n + 1) y) at hCell
  rw [he] at hCell
  have hDist : dist (levelPoint S n x) (levelPoint S (n + 1) y) ≤ sp S.L S.k (n + 1) / 2 := by
    simpa only [Δ, mem_cell, dist_eq_norm] using hCell
  have hTotal := (dist_triangle (levelPoint S n x) (levelPoint S (n + 1) y) q).trans (add_le_add hDist hNear)
  by_cases h0 : n = 0
  · subst n
    exact retained_support_wide_contains S hW _ q hq (hTotal.trans (by linarith [Lattices.sp_pos (k := S.k) S.Lpos 1]))
  · have hIn := S.layer_bonds_i_two hRM hn.succ_le hq (show dist (levelPoint S n x) q ≤ 3 / 2 * sp S.L S.k (n + 1) by
      linarith only [hTotal])
    have h1 := S.Ω_anti (Nat.pos_of_ne_zero h0) hIn
    exact retained_support_wide_contains S hW _ _ h1 (by rw [dist_self]; positivity [Lattices.sp_pos (k := S.k) S.Lpos 1])

private theorem support_data_layer_eq (S : SeqDom) (W : Set (Torus[S])) (V V' : LBond S → Matˣ)
    (hV : ∀ c ∈ retainedLayerBonds S W, V c = V' c) {j : ℕ} (hj : j ≤ S.k)
    (i : Fin 4) (x : Level[S, j]) (hx : levelPoint S j x ∈ W) (hx' : levelPoint S j (x + unit _ i) ∈ W) :
    layerConfig S V j i x = layerConfig S V' j i x := by
  classical
  unfold layerConfig
  dsimp only
  split
  · rename_i hBond
    apply hV ⟨(j, levelPoint S j x, i), hBond⟩
    refine ⟨hx, ?_⟩
    change S.bend j (levelPoint S j x) i ∈ W
    rwa [bend_eq_step, ← levelPoint_step S hj]
  · rfl

private theorem support_data_read_eq (S : SeqDom) (W : Set (Torus[S])) (hW : S.IsWide W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (V V' : LBond S → Matˣ)
    (hV : ∀ c ∈ retainedLayerBonds S W, V c = V' c)
    {j : ℕ} (hj : j ≤ S.k) (i : Fin 4) (x : Level[S, j])
    (hx : levelPoint S j x ∈ W) (hx' : levelPoint S j (x + unit _ i) ∈ W)
    {q : Torus[S]} (hq : q ∈ S.Ω j) (hNear : dist (levelPoint S j x) q ≤ sp S.L S.k j)
    (hNear' : dist (levelPoint S j (x + unit _ i)) q ≤ sp S.L S.k j) :
    dataAtLevel S V j i x = dataAtLevel S V' j i x := by
  classical
  cases j with
  | zero => exact support_data_layer_eq S W V V' hV hj i x hx hx'
  | succ n =>
    by_cases hRow : IsLayerBond S (n + 1, levelPoint S (n + 1) x, i)
    · simp only [dataAtLevel, dite_eq_left hRow]
      apply hV ⟨_, hRow⟩
      refine ⟨hx, ?_⟩
      change S.bend (n + 1) (levelPoint S (n + 1) x) i ∈ W
      rwa [bend_eq_step, ← levelPoint_step S hj]
    have hn : n < S.k := hj
    have hRoom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n :=
      (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (RetainedInteriorAveragesStep.level_size S hn)
    let z := up (hS S) S.mT S.k n x
    have hBoth (p : Level[S, n]) (hp : Bm z (hS S) p ∨ Bp z (hS S) i p) : levelPoint S n p ∈ W := by
      rcases hp with hp | hp
      · exact retained_support_data_child_on_region S hW hRM hn x hq hNear p hp
      · exact retained_support_data_child_on_region S hW hRM hn (x + unit _ i) hq hNear' p
          (bp_is_next_bm S hn hRoom x i p hp)
    simp only [dataAtLevel, dite_eq_right hRow, Mcfg_LogM]
    exact avgM_local hRoom fun μ p hp hp' => support_data_layer_eq S W V V' hV hn.le μ p (hBoth p hp) (hBoth _ hp')

/-- Equality on the data bonds of a support implies equality of all its
data plaquettes, including the one-step reads on exterior edges. -/
theorem retained_support_data_plaquette_eq (S : SeqDom) (W : Set (Torus[S])) (hW : S.IsWide W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (V V' : LBond S → Matˣ)
    (hV : ∀ c ∈ retainedLayerBonds S W, V c = V' c) (j : ℕ) (i k : Fin 4) (x : Level[S, j])
    (hp : IsDataPlaquette S j i k x) (hCorners : ∀ a b, levelPoint S j (dataCorner S j i k x a b) ∈ W) :
    plaq (dataAtLevel S V j) i k x = plaq (dataAtLevel S V' j) i k x := by
  obtain ⟨hj, hik, ⟨a, b, hq⟩, _⟩ := hp
  let q := levelPoint S j (dataCorner S j i k x a b)
  have hq' : q ∈ S.Ω j := hq
  have hNear (u v : Bool) : dist (levelPoint S j (dataCorner S j i k x u v)) q ≤ sp S.L S.k j :=
    dist_dataCorners_le S hj hik x u v a b
  have hRead := support_data_read_eq S W hW hRM V V' hV hj
  have h₁ := hRead i x (q := q) (by simpa [dataCorner] using hCorners false false)
    (by simpa [dataCorner] using hCorners true false) hq'
    (by simpa [dataCorner] using hNear false false) (by simpa [dataCorner] using hNear true false)
  have h₂ := hRead k (x + unit _ i) (q := q) (by simpa [dataCorner] using hCorners true false)
    (by simpa [dataCorner] using hCorners true true) hq'
    (by simpa [dataCorner] using hNear true false) (by simpa [dataCorner] using hNear true true)
  have h₃ := hRead i (x + unit _ k) (q := q) (by simpa [dataCorner] using hCorners false true)
    (by simpa [dataCorner, add_right_comm] using hCorners true true) hq'
    (by simpa [dataCorner] using hNear false true) (by simpa [dataCorner, add_right_comm] using hNear true true)
  have h₄ := hRead k x (q := q) (by simpa [dataCorner] using hCorners false false)
    (by simpa [dataCorner] using hCorners false true) hq'
    (by simpa [dataCorner] using hNear false false) (by simpa [dataCorner] using hNear false true)
  exact SmallPlaquettes.plaq_congr _ _ i k x h₁ h₂ h₃ h₄

/-- The actual layer data of a supported field inherit the regularity of
its prescribed data on every plaquette of the support. -/
theorem retained_support_layerData_regular_on (S : SeqDom) (W : Set (Torus[S])) (hW : S.IsWide W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (V : LBond S → Matˣ) (U : SupportedConfig S (S.ef ⁻¹' W) N)
    (hU : U ∈ SupportedDataFibre S (S.ef ⁻¹' W) V) {ε : ℝ} (hReg : RegularDataOn S W V ε) :
    RegularDataOn S W (layerData S (supportedConfigValue S (S.ef ⁻¹' W) U)) ε := by
  have hData (c : LBond S) (hc : c ∈ retainedLayerBonds S W) :
      layerData S (supportedConfigValue S (S.ef ⁻¹' W) U) c = V c := by
    have h₀ := ef_initialFine S c
    have h₁ : S.ef (ynext S c.scale (initialFine S c) c.val.2.2) = S.bend c.scale c.val.2.1 c.val.2.2 := by
      rw [ef_ynext, ef_initialFine]
      rfl
    apply hU c
    exact ⟨⟨_, (by change S.ef _ ∈ W; rw [h₀]; exact hc.1), h₀⟩,
      ⟨_, (by change S.ef _ ∈ W; rw [h₁]; exact hc.2), h₁⟩⟩
  intro j i k x hp hCorners
  rw [retained_support_data_plaquette_eq S W hW hRM _ V hData j i k x hp hCorners]
  exact hReg j i k x hp hCorners

omit [NeZero N] in
/-- Read supported data regularity in physical torus coordinates. -/
theorem retained_support_regular_data_on (S : SeqDom) (W : Set (Torus[S]))
    (V : LBond S → Matˣ) {ε : ℝ} (hReg : SupportedRegularData S (S.ef ⁻¹' W) V ε) :
    RegularDataOn S W V ε := by
  intro j i k x hp hCorners
  apply hReg j i k x hp
  intro a b
  let z := dataCorner S j i k x a b
  let y := SFCov.ups (hS S) S.mT S.k j z
  have hy : S.ef y = levelPoint S j z := levelPoint_ups S hp.1 z
  exact ⟨y, (by change S.ef y ∈ W; rw [hy]; exact hCorners a b), hy⟩

/-- The supported-data predicate gives the same bound in physical torus coordinates. -/
theorem retained_support_layerData_regular_on_of_supported (S : SeqDom) (W : Set (Torus[S])) (hW : S.IsWide W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (V : LBond S → Matˣ) (U : SupportedConfig S (S.ef ⁻¹' W) N)
    (hU : U ∈ SupportedDataFibre S (S.ef ⁻¹' W) V) {ε : ℝ} (hReg : SupportedRegularData S (S.ef ⁻¹' W) V ε) :
    RegularDataOn S W (layerData S (supportedConfigValue S (S.ef ⁻¹' W) U)) ε :=
  retained_support_layerData_regular_on S W hW hRM V U hU (retained_support_regular_data_on S W V hReg)

end

end CoreLean.RetainedVariational
