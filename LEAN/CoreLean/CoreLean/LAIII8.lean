module

public import CoreLean.ContractedCoarse
public import CoreLean.LAIII7

@[expose] public section

/-! # `prop:localised-action`(iii): the linear size of a domain containing one domain

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds": "by Lemma
`lem:contracted-geometry`(ii), with the one set `X̂` in `Y`, `d_n(Y) ⩽ d_n(X̂) + 18#(Y ∖ X̂)`".

* `size_le_size_add`: for two domains `⋃_{c ∈ C₀}□_c ⊂ ⋃_{c ∈ C}□_c` of one grid (`GDom`), `C₀` not empty,
  `d(C) ⩽ d(C₀) + 18#(C ∖ C₀)`: `contracted_ii` with the one set `C₀` (`ι = Unit`, `D = ∅`) in the grid `unitGrid`
  (`d_empty_eq_size`), the cubes of the grid contained in the union being those of the centres (`card_cubesIn_sdiff_le`).
* `linearSize_le_add`: the same for unions of cubes of `π_n`, `d_n(Y) ⩽ d_n(Y₀) + 18#(Y ∖ Y₀)`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean

open Lattices DomainGrid

section

variable {s p : ℝ} {N : ℕ} [NeZero N]

/-- The cubes of the grid in the union of the cubes of `C` and not in that of `C₀` are at most `#(C ∖ C₀)`. -/
theorem card_cubesIn_sdiff_le (hs : 0 < s) (h : s * N = p) {C C₀ : Finset (Tor p)} (hC : (C : Set (Tor p)) ⊆ Lat p s)
    (hC₀ : C₀ ⊆ C) :
    (cubesIn h (⋃ c ∈ C, cell s c) \ cubesIn h (⋃ c ∈ C₀, cell s c)).card ≤ (C \ C₀).card := by
  refine Finset.card_le_card_of_injOn (fun k => castP h (centre s N k)) (fun k hk => ?_) ?_
  · obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.1 hk
    have hm := castP_centre_mem_of_cube_subset hs h hC ((mem_cubesIn_castP h _ k).1 (by simpa using hk1))
    refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨by simpa using hm, fun hc₀ => hk2 ?_⟩)
    refine (mem_cubesIn_castP h _ k).2 ?_
    rw [castP_image_cube h k]
    exact fun y hy => mem_iUnion₂.2 ⟨_, hc₀, hy⟩
  · intro k _ k' _ e
    have e' := castP_injective h e
    revert e'
    subst h
    exact centre_injective hs

/-- **`d(C) ⩽ d(C₀) + 18#(C ∖ C₀)`** for two connected sets of cubes of one grid (see the module documentation). -/
theorem size_le_size_add (hs : 0 < s) (h : s * N = p) {C C₀ : Finset (Tor p)} (hC : (C : Set (Tor p)) ⊆ Lat p s)
    (hC₀ : C₀ ⊆ C) (hZ : (Contracted.Grid.unitGrid s N hs).Conn (cubesIn h (⋃ c ∈ C, cell s c)))
    (hY : (Contracted.Grid.unitGrid s N hs).Conn (cubesIn h (⋃ c ∈ C₀, cell s c))) :
    size s N (cubesIn h (⋃ c ∈ C, cell s c)) ≤
      size s N (cubesIn h (⋃ c ∈ C₀, cell s c)) + 18 * (C \ C₀).card := by
  have hsub : cubesIn h (⋃ c ∈ C₀, cell s c) ⊆ cubesIn h (⋃ c ∈ C, cell s c) := fun k hk => by
    refine (mem_cubesIn_castP h _ k).2 ((((mem_cubesIn_castP h _ k).1 hk)).trans fun y hy => ?_)
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨c, hC₀ hc, hyc⟩
  have H := Contracted.Grid.contracted_ii (g := Contracted.Grid.unitGrid s N hs) (ι := Unit) hZ
    (fun _ => cubesIn h (⋃ c ∈ C₀, cell s c)) (fun _ => hY) (fun _ => hsub)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) ∅ (Finset.empty_subset _)
  simp only [Finset.empty_inter, Finset.univ_unique, Finset.singleton_biUnion,
    Finset.sum_const, Finset.card_singleton, one_smul] at H
  erw [Contracted.Grid.d_empty_eq_size, Contracted.Grid.d_empty_eq_size] at H
  have hcard := card_cubesIn_sdiff_le hs h hC hC₀
  have hcard' : ((cubesIn h (⋃ c ∈ C, cell s c) \ cubesIn h (⋃ c ∈ C₀, cell s c)).card : ℝ) ≤ (C \ C₀).card := by
    exact_mod_cast hcard
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcard' (by norm_num : (0 : ℝ) ≤ 18)))

end

section Coarse

variable {s p : ℝ} {N : ℕ} [NeZero N]

theorem castP_image_closedBall {a b : ℝ} (h : a = b) (x : Fin 4 → AddCircle a) (r : ℝ) :
    castP h '' Metric.closedBall x r = Metric.closedBall (castP h x) r := by
  subst h; exact Set.image_id' _

/-- The image of a connected set of cubes under `K` is connected. -/
theorem conn_image_K {g : Contracted.Grid} {h n' : ℕ} (hn : g.n = (2 * h + 1) * n') {Z : Finset g.Idx}
    (hZ : g.Conn Z) : (Contracted.Grid.coarse g h n' hn).Conn (Z.image (Contracted.Grid.K hn)) := by
  obtain ⟨hne, hR⟩ := Contracted.Grid.conn_iff.1 hZ
  refine Contracted.Grid.conn_iff.2 ⟨hne.image _, fun A hA B hB => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hA
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hB
  refine Relation.ReflTransGen.lift' (Contracted.Grid.K hn) (fun u v huv => ?_) _ _ (hR a ha b hb)
  show Relation.ReflTransGen _ (Contracted.Grid.K hn u) (Contracted.Grid.K hn v)
  rcases Contracted.Grid.K_adj (hn := hn) huv.1 with heq | hadj
  · rw [heq]
  · exact Relation.ReflTransGen.single ⟨hadj, Finset.mem_image_of_mem _ huv.2.1,
      Finset.mem_image_of_mem _ huv.2.2⟩

/-- The coarse cube of `K` is the cube of the grid of side `(2h+1)s`, in `Tor p`. -/
theorem castP_coarse_cube (hs : 0 < s) {h n' : ℕ} (hn : (Contracted.Grid.unitGrid s N hs).n = (2 * h + 1) * n') [NeZero n'] (hp : s * N = p)
    (hp' : ((2 * h + 1 : ℕ) : ℝ) * s * n' = p)
    (C : (Contracted.Grid.coarse (Contracted.Grid.unitGrid s N hs) h n' hn).Idx) :
    castP hp '' (Contracted.Grid.coarse (Contracted.Grid.unitGrid s N hs) h n' hn).cube C =
      castP hp' '' cube (((2 * h + 1 : ℕ) : ℝ) * s) n' C := by
  unfold Contracted.Grid.cube cube
  erw [castP_image_closedBall hp, castP_image_closedBall hp']
  congr 1
  unfold Contracted.Grid.centre centre Contracted.Grid.lift lift proj
  exact (castP_proj hp _).trans (castP_proj hp' _).symm

theorem castP_fine_cube (hs : 0 < s) (hp : s * N = p) (k : Fin 4 → ZMod N) :
    castP hp '' (Contracted.Grid.unitGrid s N hs).cube k = castP hp '' cube s N k := rfl

/-- **The cubes of the coarse grid in the union of the cells `C'` are the images under `K` of the cubes of `X`**, when
every cell of `C'` contains a cube of `X` and the centre of every cube of `X` lies in a cell of `C'`. -/
theorem cubesIn_coarse_eq (hs : 0 < s) {h n' : ℕ} (hn : (Contracted.Grid.unitGrid s N hs).n = (2 * h + 1) * n') [NeZero n'] (hp : s * N = p)
    {s' : ℝ} (hs's : s' = ((2 * h + 1 : ℕ) : ℝ) * s) (hp' : s' * n' = p) {X : Set (Tor p)} {C' : Set (Tor p)}
    (hC' : C' ⊆ Lat p s')
    (hcov : ∀ c ∈ C', ∃ c'' ∈ Lat p s, cell s c'' ⊆ X ∧ cell s c'' ⊆ cell s' c)
    (hcen : ∀ k ∈ cubesIn hp X, castP hp (centre s N k) ∈ ⋃ c ∈ C', cell s' c) :
    cubesIn hp' (⋃ c ∈ C', cell s' c) =
      (cubesIn hp X).image (Contracted.Grid.K (g := Contracted.Grid.unitGrid s N hs) hn) := by
  subst hs's
  have hs' : 0 < ((2 * h + 1 : ℕ) : ℝ) * s := by positivity
  -- a fine centre in a coarse cube determines it
  have hK : ∀ (k : Fin 4 → ZMod N) (C : Fin 4 → ZMod n'),
      castP hp (centre s N k) ∈ castP hp' '' cube (((2 * h + 1 : ℕ) : ℝ) * s) n' C →
      C = Contracted.Grid.K (g := Contracted.Grid.unitGrid s N hs) hn k := fun k C hkC => by
    rw [← castP_coarse_cube hs hn hp hp' C] at hkC
    obtain ⟨w, hw, hwk⟩ := hkC
    have hwk' := castP_injective hp hwk
    subst hwk'
    exact Contracted.Grid.coarse_eq_of_mem (g := Contracted.Grid.unitGrid s N hs) hw
  ext C
  constructor
  · intro hC
    have hcC := castP_centre_mem_of_cube_subset hs' hp' hC' ((mem_cubesIn_castP hp' _ C).1 hC)
    obtain ⟨c'', hc''L, hc''X, hc''c⟩ := hcov _ hcC
    obtain ⟨k, rfl⟩ := exists_castP_centre hp hc''L
    refine Finset.mem_image.2 ⟨k, (mem_cubesIn_castP hp X k).2 ((castP_image_cube hp k).symm ▸ hc''X), ?_⟩
    refine (hK k C ?_).symm
    rw [castP_image_cube hp' C]
    exact hc''c (mem_cell.2 (by rw [sub_self, norm_zero]; exact div_nonneg hs.le (by norm_num)))
  · intro hC
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨c, hcC, hkc⟩ := mem_iUnion₂.1 (hcen k hk)
    obtain ⟨C, rfl⟩ := exists_castP_centre hp' (hC' hcC)
    have hCK := hK k C (by rw [castP_image_cube hp' C]; exact hkc)
    rw [← hCK]
    refine (mem_cubesIn_castP hp' _ C).2 ?_
    rw [castP_image_cube hp' C]
    exact fun y hy => mem_iUnion₂.2 ⟨_, hcC, hy⟩

end Coarse

namespace RetainedUnit

open SeqDom SequenceAverages WalkFamilies

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The cubes of `π_n` in `X̂` are the images under the coarsening `K` of the cubes of `X`** (`cubesIn_coarse_eq`), for a
domain `X ∈ 𝐃_j`, `j ⩽ n`. -/
theorem cubesIn_hat_eq (hmn : S.mM + n ≤ (TT).mT + (TT).k) {j : ℕ} (hjn : j ≤ n) (hnk : n ≤ S.k)
    {X : Set (Tor (ellT S.L S.mT))} (hX : RetainedSmallField.IsLocDomain S j X) :
    ∃ (h₀ : ℕ) (hN : (Contracted.Grid.unitGrid (RetainedSmallField.gridSide S (S.L ^ S.mM) j)
        (RetainedSmallField.scaleCells S j) (RetainedSmallField.gridSide_pos S S.mM j)).n =
        (2 * h₀ + 1) * RetainedSmallField.scaleCells S n),
      cubesIn (RetainedSmallField.scale_period S hnk) (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X)) =
        (cubesIn (RetainedSmallField.scale_period S (le_trans hjn hnk)) X).image (Contracted.Grid.K hN) := by
  have hjk : j ≤ S.k := le_trans hjn hnk
  obtain ⟨h₀, hh₀⟩ : Odd (S.L ^ (n - j)) := S.L_odd.pow
  have hmnS : S.mM + n ≤ S.mT + S.k := hmn
  have hN : RetainedSmallField.scaleCells S j = (2 * h₀ + 1) * RetainedSmallField.scaleCells S n := by
    unfold RetainedSmallField.scaleCells
    rw [← hh₀, ← mul_assoc, mul_comm (S.L ^ (n - j)) 2, mul_assoc, ← pow_add]
    congr 2
    omega
  have hs : 0 < RetainedSmallField.gridSide S (S.L ^ S.mM) j := RetainedSmallField.gridSide_pos S S.mM j
  have hs's : RetainedSmallField.gridSide S (S.L ^ S.mM) n =
      ((2 * h₀ + 1 : ℕ) : ℝ) * RetainedSmallField.gridSide S (S.L ^ S.mM) j := by
    rw [GridMaps.gridSide_eq_piSide, GridMaps.gridSide_eq_piSide, WalkFamilies.piSide_eq, WalkFamilies.piSide_eq,
      ← hh₀]
    have e : S.mM + n = (n - j) + (S.mM + j) := by omega
    rw [e, pow_add]
    push_cast
    ring
  have : NeZero (RetainedSmallField.scaleCells S n) := ⟨by unfold RetainedSmallField.scaleCells; have := S.Lpos; positivity⟩
  have hXc : RetainedSmallField.IsCubeUnion (TT) (piSide (S := TT) S.mM j) X := hX.isCubeUnion
  have hYdef : centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X) =
      ⋃ c ∈ {c : Tor (ellT S.L S.mT) | c ∈ hatCells S n mw hmw' hC hmn X},
        cell (RetainedSmallField.gridSide S (S.L ^ S.mM) n) c := by
    unfold centreYc; rfl
  have hE := cubesIn_coarse_eq hs (h := h₀) (n' := RetainedSmallField.scaleCells S n) hN
    (RetainedSmallField.scale_period S hjk) hs's (RetainedSmallField.scale_period S hnk) (X := X)
    (C' := {c : Tor (ellT S.L S.mT) | c ∈ hatCells S n mw hmw' hC hmn X})
    (fun c hc => (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (Finset.mem_filter.1 hc).1)
    (fun c hc => hatCells_cover S n mw hmw' hC hmn hjn hXc hc)
    (fun k hk => by
      have h1 := (mem_cubesIn_castP _ X k).1 hk
      have h2 : castP (RetainedSmallField.scale_period S hjk) (centre _ _ k) ∈ X := h1 (mem_image_of_mem _
        (Metric.mem_closedBall_self (by linarith)))
      have h3 := cubeUnion_sub_centre_hat_le S n mw hmw' hC hmn hjn hXc h2
      rw [hYdef] at h3
      exact h3)
  refine ⟨h₀, hN, ?_⟩
  rw [hYdef]
  exact hE

/-- **`X̂` is connected**: for a domain `X ∈ 𝐃_j`, `j ⩽ n`, which is not empty, the cubes of the grid `π_n` in `X̂` are the
images of the cubes of `X` under the coarsening `K` (`cubesIn_coarse_eq`), so they form a connected set
(`conn_image_K`). -/
theorem conn_hat (hmn : S.mM + n ≤ (TT).mT + (TT).k) {j : ℕ} (hjn : j ≤ n) (hnk : n ≤ S.k)
    {X : Set (Tor (ellT S.L S.mT))} (hX : RetainedSmallField.IsLocDomain S j X) (hne : X.Nonempty) :
    (Contracted.Grid.unitGrid (RetainedSmallField.gridSide S (S.L ^ S.mM) n) (RetainedSmallField.scaleCells S n)
      (RetainedSmallField.gridSide_pos S S.mM n)).Conn
      (cubesIn (RetainedSmallField.scale_period S hnk) (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X))) := by
  obtain ⟨h₀, hN, hE⟩ := cubesIn_hat_eq S n mw hmw' hC hmn hjn hnk hX
  have hs : 0 < RetainedSmallField.gridSide S (S.L ^ S.mM) j := RetainedSmallField.gridSide_pos S S.mM j
  have : NeZero (RetainedSmallField.scaleCells S n) := ⟨by unfold RetainedSmallField.scaleCells; have := S.Lpos; positivity⟩
  erw [hE]
  exact conn_image_K _ (connected_cubesIn hs (RetainedSmallField.scale_period S (le_trans hjn hnk)) hX hne)

/-- **`d_n(Y) ⩽ d_n(X̂) + 18#(Y ∖ X̂)`** (see the module documentation), for a domain `Y ∈ 𝐃_n` containing `X̂`. -/
theorem linearSize_le_hat_add (hmn : S.mM + n ≤ (TT).mT + (TT).k) {j : ℕ} (hjn : j ≤ n) (hnk : n ≤ S.k)
    {X : Set (Tor (ellT S.L S.mT))} (hX : RetainedSmallField.IsLocDomain S j X) (hne : X.Nonempty)
    {Y : Finset (Tor (ellT (TT).L (TT).mT))} (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hYd : RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y))
    (hXY : hatCells S n mw hmw' hC hmn X ⊆ Y) :
    RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y) ≤
      RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X)) +
        18 * (Y \ hatCells S n mw hmw' hC hmn X).card := by
  have hs : 0 < RetainedSmallField.gridSide S (S.L ^ S.mM) n := RetainedSmallField.gridSide_pos S S.mM n
  have : NeZero (RetainedSmallField.scaleCells S n) := ⟨by unfold RetainedSmallField.scaleCells; have := S.Lpos; positivity⟩
  have hneY : (centreYc S n mw hmw' hC Y).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (cubeUnion_sub_centre_hat_le S n mw hmw' hC hmn hjn hX.isCubeUnion hx)
    exact ⟨x, mem_iUnion₂.2 ⟨c, hXY hc, hxc⟩⟩
  refine (RetainedSmallField.linearSize_eq_size S hnk _).trans_le (le_of_le_of_eq ?_
    (congrArg (· + 18 * ((Y \ hatCells S n mw hmw' hC hmn X).card : ℝ))
      (RetainedSmallField.linearSize_eq_size S hnk _).symm))
  exact size_le_size_add hs (RetainedSmallField.scale_period S hnk)
    (fun c hc => (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (hYL hc)) hXY
    (connected_cubesIn hs (RetainedSmallField.scale_period S hnk) hYd hneY)
    (conn_hat S n mw hmw' hC hmn hjn hnk hX hne)

end RetainedUnit

end CoreLean
