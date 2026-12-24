module

public import CoreLean.ParamGen

@[expose] public section

/-!
# The parameters of the cubes which meet `X⁺(ω)`

The remark after `lem:walk-expansion-parameters` (core l. 9764): the cluster expansion attaches the parameters to the
cubes of a coarser grid and takes the product over the cubes which meet `X⁺(ω)`, the set of the points within the
`ℓ^∞`-distance `a_n` of `X(ω)`.

* `Xplus n ω` (a set of the torus, the union of the closed cubes `Q_l`), `X_sub_Xplus`; `cellsP`: the cells of `σ₀` (of the grid of side `Ma_n`, `M = L^m`) which meet `X⁺(ω)`;
* `Xplus_sub_YSigma`: if these cells lie in `σ`, then `X⁺(ω) ⊆ Y(σ)`;
* `paramP_walks`: the bound of `lem:parameter-walks`, `|s_ω| ≤ e^{16κ₁}e^{δd_ω(y, y')/2}`, for these parameters. It is
  `parameter_walks` for the sets `C_l⁺` of the points within `a_n` of the enlarged cubes `□̃_l^{r_l+9}`, whose
  coordinate diameters are at most `2(R_W + 10)M_wa_n + 2a_n`, less than a quarter of `Ma_n` when
  `M ≥ (20 + 2R_W)LM_w` and `L > 4`; the infimum `d_ω` over the chains of the larger sets `C_l⁺` is at most that over
  the chains of the sets `C_l`.
-/

open Finset
open scoped Classical ENNReal

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **`X⁺(ω)`**: the points of the torus within the `ℓ^∞`-distance `a_n` of `X(ω)`, the union of the closed cubes
`Q_l` of the radii `(r_l + 10)M_wa_{j_l} + a_n` about the centres of the cubes of the walk. -/
def Xplus (n : ℕ) (ω : RWalk hD RW) : Set Torus :=
  ⋃ c ∈ ω.cubes, Metric.closedBall (cubeC hM hR (q := c.1)) (((c.2 : ℝ) + 10) * sM S c.1.1 + sp S.L S.k n)

lemma X_sub_Xplus (n : ℕ) (ω : RWalk hD RW) {x : Fine} (hx : x ∈ ω.X) : S.ef x ∈ Xplus n ω := by
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
  refine Set.mem_iUnion₂.mpr ⟨c, hc, Metric.mem_closedBall.2 ?_⟩
  have h1 : dist (S.ef x) (cubeC hM hR (q := c.1)) ≤ (((c.2 + 9 : ℕ) : ℝ) + 1) * sM S c.1.1 := hxc
  have := Lattices.sp_pos (k := S.k) S.Lpos n
  push_cast at h1
  linarith

/-- The cells `Δ ∈ σ₀` which meet `X⁺(ω)`. -/
def meetCellsP (m n : ℕ) (Yc : Set Torus) (ω : RWalk hD RW) : Set Torus :=
  {c | c ∈ paramCubes (S := S) m n Yc ∧ ∃ y ∈ Xplus n ω, y ∈ cell (piSide (S := S) m n) c}

lemma meetCellsP_finite {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) (Yc : Set Torus) (ω : RWalk hD RW) :
    (meetCellsP m n Yc ω).Finite :=
  (lat_piSide_finite hmn).subset fun _ hc => hc.1.1

/-- **The cells of `σ₀` which meet `X⁺(ω)`**, as a finite set. -/
def cellsP {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) (Yc : Set Torus) (ω : RWalk hD RW) : Finset Torus :=
  (meetCellsP_finite hmn Yc ω).toFinset

lemma mem_cellsP {m n : ℕ} {hmn : m + n ≤ S.mT + S.k} {Yc : Set Torus} {ω : RWalk hD RW} {c : Torus} :
    c ∈ cellsP hmn Yc ω ↔ c ∈ meetCellsP m n Yc ω :=
  Set.Finite.mem_toFinset _

/-- **`X⁺(ω) ⊆ Y(σ)`** when the cells of `σ₀` which meet `X⁺(ω)` belong to `σ`. -/
lemma Xplus_sub_YSigma {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {Yc : Set Torus} {σ : Finset Torus}
    (hpos : 0 < piSide (S := S) m n) (ω : RWalk hD RW) (h : ∀ c ∈ cellsP hmn Yc ω, c ∈ σ) :
    Xplus n ω ⊆ Yc ∪ ⋃ c ∈ σ, cell (piSide (S := S) m n) c := by
  intro y hy
  obtain ⟨c, hcL, hyc⟩ := cells_cover hpos y
  by_cases hY : cell (piSide (S := S) m n) c ⊆ Yc
  · exact Or.inl (hY hyc)
  · exact Or.inr (Set.mem_biUnion (h c (mem_cellsP.2 ⟨⟨hcL, hY⟩, y, hy, hyc⟩)) hyc)

/-- **`Y⁻`**: the sites of `Y` at the `ℓ^∞`-distance at least `a_0` from the sites outside `Y`. -/
def Yminus (Y : Set Fine) : Set Fine :=
  {x | x ∈ Y ∧ ∀ z, z ∉ Y → SequenceAverages.a0 S ≤ dist (S.ef x) (S.ef z)}

lemma Yminus_sub (Y : Set Fine) : Yminus (S := S) Y ⊆ Y := fun _ hx => hx.1

lemma a0_le_sp (n : ℕ) : SequenceAverages.a0 S ≤ sp S.L S.k n := by
  unfold SequenceAverages.a0 sp
  have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have h0 : 0 < eta S.L S.k := by
    have := Lattices.sp_pos (k := S.k) S.Lpos 0
    simpa [sp] using this
  nlinarith

/-- **`X(ω) ⊆ Y⁻`** when `X⁺(ω)` lies in the set `Y_T` of the torus of which `Y` is the preimage: a site within `a_0`
of `X(ω)` is within `a_n ≥ a_0` of it, hence in `X⁺(ω) ⊆ Y_T`. -/
lemma X_sub_Yminus {n : ℕ} {ω : RWalk hD RW} {YT : Set Torus} (h : Xplus n ω ⊆ YT) :
    ω.X ⊆ Yminus (S := S) (S.ef ⁻¹' YT) := fun x hx => by
  refine ⟨h (X_sub_Xplus n ω hx), fun z hz => ?_⟩
  by_contra hlt
  push Not at hlt
  apply hz
  apply h
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
  refine Set.mem_iUnion₂.mpr ⟨c, hc, Metric.mem_closedBall.2 ?_⟩
  have h1 : dist (S.ef x) (cubeC hM hR (q := c.1)) ≤ (((c.2 + 9 : ℕ) : ℝ) + 1) * sM S c.1.1 := hxc
  have h2 := a0_le_sp (S := S) n
  have h3 := dist_triangle (S.ef z) (S.ef x) (cubeC hM hR (q := c.1))
  rw [dist_comm] at hlt
  push_cast at h1
  linarith

/-! ### The bound of the parameters -/

/-- The sets `C_l⁺ = Q_l`: the closed cubes about the centres of the cubes of a walk. -/
def walkCP (n : ℕ) (ω : RWalk hD RW) (l : ℕ) : Set Torus :=
  if h : l < ω.cubes.length then
    Metric.closedBall (cubeC hM hR (q := (ω.cubes[l]).1))
      (((((ω.cubes[l]).2 : ℕ) : ℝ) + 10) * sM S (ω.cubes[l]).1.1 + sp S.L S.k n)
  else ∅

lemma walkCP_of_lt (n : ℕ) (ω : RWalk hD RW) {l : ℕ} (h : l < ω.cubes.length) :
    walkCP n ω l = Metric.closedBall (cubeC hM hR (q := (ω.cubes[l]).1))
      (((((ω.cubes[l]).2 : ℕ) : ℝ) + 10) * sM S (ω.cubes[l]).1.1 + sp S.L S.k n) := by
  simp only [walkCP, h, ↓reduceDIte]

lemma walkC_sub_walkCP (n : ℕ) (ω : RWalk hD RW) (l : ℕ) : walkC ω l ⊆ walkCP n ω l := by
  by_cases h : l < ω.cubes.length
  · rw [walkC_of_lt ω h, walkCP_of_lt n ω h]
    rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall]
    have h1 : dist (S.ef z) (cubeC hM hR (q := (ω.cubes[l]).1)) ≤
        ((((ω.cubes[l]).2 + 9 : ℕ) : ℝ) + 1) * sM S (ω.cubes[l]).1.1 := hz
    have := Lattices.sp_pos (k := S.k) S.Lpos n
    push_cast at h1
    linarith
  · simp [walkC, h]

/-- `X(ω)` of the sets `C⁺` is `X⁺(ω)`. -/
lemma mem_Xω_walkCP (n : ℕ) (ω : RWalk hD RW) (x : Torus) :
    x ∈ Xω (walkCP n ω) (ω.cubes.length - 1) ↔ x ∈ Xplus n ω := by
  have h0 := length_pos ω
  constructor
  · rintro ⟨l, hl, hx⟩
    have hl' : l < ω.cubes.length := by omega
    rw [walkCP_of_lt n ω hl'] at hx
    exact Set.mem_iUnion₂.mpr ⟨_, List.getElem_mem hl', hx⟩
  · intro hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨l, by omega, by rw [walkCP_of_lt n ω hl]; exact hxc⟩

/-- The sets `C_l⁺` have a coordinate diameter of at most `2(R_W + 10)M_wa_n + 2a_n`. -/
lemma walkCP_coord_le (ω : RWalk hD RW) {n : ℕ} (hn : S.Ω (n + 1) = ∅) {l : ℕ} {x x' : Torus}
    (hx : x ∈ walkCP n ω l) (hx' : x' ∈ walkCP n ω l) (ν : Fin 4) :
    ‖x ν - x' ν‖ ≤ 2 * ((RW : ℝ) + 10) * sM S n + 2 * sp S.L S.k n := by
  by_cases hl : l < ω.cubes.length
  · rw [walkCP_of_lt n ω hl, Metric.mem_closedBall] at hx hx'
    have hmem := ω.mem _ (List.getElem_mem hl)
    have hj := cube_scale_le hD hn hmem.1
    have hr : ((ω.cubes[l].2 : ℕ) : ℝ) ≤ RW := by exact_mod_cast hmem.2
    have hsj : sM S (ω.cubes[l]).1.1 ≤ sM S n := sM_mono hj
    have hs0 : 0 < sM S (ω.cubes[l]).1.1 := sM_pos _
    have hρ : ((((ω.cubes[l]).2 : ℕ) : ℝ) + 10) * sM S (ω.cubes[l]).1.1 ≤ ((RW : ℝ) + 10) * sM S n :=
      mul_le_mul (by linarith) hsj hs0.le (by positivity)
    have h1 : ‖x ν - cubeC hM hR (q := (ω.cubes[l]).1) ν‖ ≤
        ((((ω.cubes[l]).2 : ℕ) : ℝ) + 10) * sM S (ω.cubes[l]).1.1 + sp S.L S.k n :=
      (norm_le_pi_norm (x - cubeC hM hR (q := (ω.cubes[l]).1)) ν).trans (by rw [← dist_eq_norm]; exact hx)
    have h2 : ‖x' ν - cubeC hM hR (q := (ω.cubes[l]).1) ν‖ ≤
        ((((ω.cubes[l]).2 : ℕ) : ℝ) + 10) * sM S (ω.cubes[l]).1.1 + sp S.L S.k n :=
      (norm_le_pi_norm (x' - cubeC hM hR (q := (ω.cubes[l]).1)) ν).trans (by rw [← dist_eq_norm]; exact hx')
    calc ‖x ν - x' ν‖ ≤ ‖x ν - cubeC hM hR (q := (ω.cubes[l]).1) ν‖ +
          ‖cubeC hM hR (q := (ω.cubes[l]).1) ν - x' ν‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ((RW : ℝ) + 10) * sM S n + 2 * sp S.L S.k n := by
          rw [norm_sub_rev (cubeC hM hR (q := (ω.cubes[l]).1) ν)]; linarith
  · simp [walkCP, hl] at hx

lemma walkCP_nonempty (n : ℕ) (ω : RWalk hD RW) {l : ℕ} (hl : l ≤ ω.cubes.length - 1) :
    (walkCP n ω l).Nonempty :=
  (walkC_nonempty ω hl).mono (walkC_sub_walkCP n ω l)

/-- `|s_ω|` for the cells meeting `X⁺(ω)` as a product over the cells of the system `closedSys`. -/
lemma norm_cellParamP_eq {m n : ℕ} {K : ℕ} (hmn : m + n ≤ S.mT + S.k) (hK : 0 < K) (ha : 0 < piSide (S := S) m n)
    (hp : ellT S.L S.mT = K * piSide (S := S) m n) (Yc : Set Torus) (s : Torus → ℂ) (ω : RWalk hD RW) :
    ‖cellParam (cellsP hmn Yc) s ω‖ =
      ∏ c ∈ (univ.filter fun c : (closedSys hK ha hp).ι => c.1 ∈ paramCubes (S := S) m n Yc).filter
        (fun c => ∃ x ∈ Xω (walkCP n ω) (ω.cubes.length - 1), (closedSys hK ha hp).R x c), ‖s c.1‖ := by
  rw [cellParam, norm_prod]
  refine Eq.trans ?_ (prod_map ((univ.filter fun c : (closedSys hK ha hp).ι => c.1 ∈ paramCubes (S := S) m n Yc).filter
    (fun c => ∃ x ∈ Xω (walkCP n ω) (ω.cubes.length - 1), (closedSys hK ha hp).R x c))
    (Function.Embedding.subtype fun x => x ∈ (lat_finite hK hp).toFinset) fun c => ‖s c‖)
  refine prod_congr ?_ fun _ _ => rfl
  ext c
  rw [mem_cellsP]
  constructor
  · rintro ⟨hc, x, hx, hxc⟩
    exact mem_map.mpr ⟨⟨c, (Set.Finite.mem_toFinset _).mpr hc.1⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc⟩, x, (mem_Xω_walkCP n ω _).mpr hx, hxc⟩, rfl⟩
  · intro h
    obtain ⟨c', hc', rfl⟩ := mem_map.mp h
    obtain ⟨hc1, x, hx, hxc⟩ := mem_filter.mp hc'
    exact ⟨(mem_filter.mp hc1).2, x, (mem_Xω_walkCP n ω x).mp hx, hxc⟩

variable (hD) in
/-- **`lem:parameter-walks` for the cells which meet `X⁺(ω)`** (the remark after `lem:walk-expansion-parameters`). -/
theorem paramP_walks (h4L : 4 < S.L) {m n : ℕ} (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m)
    (hn : S.Ω (n + 1) = ∅) (hmn : m + n ≤ S.mT + S.k) (Yc : Set Torus) (s : Torus → ℂ) {κp δ : ℝ}
    (hκ : 0 ≤ κp) (hδ : 0 < δ) (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m)
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κp) (ω : RWalk hD RW) (y y' : Fine) :
    ‖cellParam (cellsP hmn Yc) s ω‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * ω.dist y y') := by
  have han : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have hLm : (0 : ℝ) < ((S.L ^ m : ℕ) : ℝ) := by have := S.Lpos; positivity
  have ha : 0 < piSide (S := S) m n := mul_pos hLm han
  have hK : 0 < 2 * S.L ^ (S.mT + S.k - (m + n)) := by have := S.Lpos; positivity
  have hp : ellT S.L S.mT = ((2 * S.L ^ (S.mT + S.k - (m + n)) : ℕ) : ℝ) * piSide (S := S) m n :=
    RetainedSmallField.ellT_eq_gridSide S hmn
  have hw1 : ∀ u v, ENNReal.ofReal (dist1 u v) ≤ wn (S := S) n u v := fun u v => by
    have := dist1_le_mul_wdist (S.toContSeq).D (n := n) (by rw [D_Ω]; exact hn) u v
    rwa [D_a] at this
  have hwt : ∀ u v, wn (S := S) n u v ≠ ⊤ := fun u v =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wdist_ne_top _ _ _)
  have hsM : 0 < sM S n := sM_pos n
  have hε : 0 ≤ 2 * ((RW : ℝ) + 10) * sM S n + 2 * sp S.L S.k n := by positivity
  -- `4ε < Ma_n`
  have hεM : 4 * (2 * ((RW : ℝ) + 10) * sM S n + 2 * sp S.L S.k n) < (closedSys hK ha hp).M := by
    change 4 * (2 * ((RW : ℝ) + 10) * sM S n + 2 * sp S.L S.k n) < ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n
    have h1 : ((((20 + 2 * RW) * S.L * S.L ^ S.mM : ℕ)) : ℝ) ≤ ((S.L ^ m : ℕ) : ℝ) := by exact_mod_cast hMw
    have h4 : (5 : ℝ) ≤ S.L := by exact_mod_cast h4L
    have hW : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
    have h2 : 4 * (2 * ((RW : ℝ) + 10) * ((S.L ^ S.mM : ℕ) : ℝ) + 2) < ((S.L ^ m : ℕ) : ℝ) := by
      push_cast at h1 hW ⊢
      have hRW : (0 : ℝ) ≤ RW := Nat.cast_nonneg _
      have h3 : 4 * (2 * ((RW : ℝ) + 10) * (S.L : ℝ) ^ S.mM + 2) <
          (20 + 2 * (RW : ℝ)) * (S.L : ℝ) * (S.L : ℝ) ^ S.mM := by
        have h5 : 5 * ((20 + 2 * (RW : ℝ)) * (S.L : ℝ) ^ S.mM) ≤ (S.L : ℝ) * ((20 + 2 * (RW : ℝ)) * (S.L : ℝ) ^ S.mM) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        have h6 : 0 ≤ (RW : ℝ) * (S.L : ℝ) ^ S.mM := by positivity
        nlinarith
      linarith
    unfold sM
    calc 4 * (2 * ((RW : ℝ) + 10) * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) + 2 * sp S.L S.k n)
        = 4 * (2 * ((RW : ℝ) + 10) * ((S.L ^ S.mM : ℕ) : ℝ) + 2) * sp S.L S.k n := by ring
      _ < ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n := mul_lt_mul_of_pos_right h2 han
  have hδ' : 0 < δ / sp S.L S.k n := div_pos hδ han
  have hδM' : 2 ^ 14 * κp ≤ δ / sp S.L S.k n * (closedSys hK ha hp).M := by
    change 2 ^ 14 * κp ≤ δ / sp S.L S.k n * (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n)
    rw [show δ / sp S.L S.k n * (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) = δ * (S.L : ℝ) ^ m by
      push_cast; field_simp]
    exact hδM
  have hs' : ∀ c ∈ univ.filter (fun c : (closedSys hK ha hp).ι => c.1 ∈ paramCubes (S := S) m n Yc),
      ‖s c.1‖ ≤ Real.exp κp := fun c hc => hs c.1 (mem_filter.mp hc).2
  have key := parameter_walks (wn (S := S) n) hw1 hwt (closedSys hK ha hp) (walkCP n ω) (ω.cubes.length - 1) hε
    hεM (fun l _ x hx x' hx' ν => walkCP_coord_le ω hn hx hx' ν) (fun l hl => walkCP_nonempty n ω hl) (S.ef y)
    (S.ef y') _ (fun c => s c.1) hκ hδ' hδM' hs'
  rw [norm_cellParamP_eq hmn hK ha hp]
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
  -- the infimum over the chains of the larger sets is at most that over the chains of the sets `C_l`
  have hmono : dω (wn (S := S) n) (walkCP n ω) (ω.cubes.length - 1) (S.ef y) (S.ef y') ≤
      dω (wn (S := S) n) (walkC ω) (ω.cubes.length - 1) (S.ef y) (S.ef y') :=
    le_iInf₂ fun z hz => iInf₂_le z fun l hl => walkC_sub_walkCP n ω l (hz l hl)
  have hd := dω_walkC_le ω n y y'
  have hfin : dω (wn (S := S) n) (walkC ω) (ω.cubes.length - 1) (S.ef y) (S.ef y') ≠ ⊤ := by
    have hz : ∀ l, ∃ x, l ≤ ω.cubes.length - 1 → x ∈ walkC ω l := fun l => by
      by_cases hl : l ≤ ω.cubes.length - 1
      · obtain ⟨x, hx⟩ := walkC_nonempty ω hl
        exact ⟨x, fun _ => hx⟩
      · exact ⟨S.ef y, fun h => absurd h hl⟩
    choose z hz using hz
    refine ne_top_of_le_ne_top ?_ (iInf₂_le z fun l hl => hz l hl)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hwt _ _, ENNReal.sum_ne_top.2 fun l _ => hwt _ _⟩,
      hwt _ _⟩
  have hle := ENNReal.toReal_mono hfin hmono
  calc δ / sp S.L S.k n / 2 * (dω (wn (S := S) n) (walkCP n ω) (ω.cubes.length - 1) (S.ef y) (S.ef y')).toReal
      ≤ δ / sp S.L S.k n / 2 * (sp S.L S.k n * ω.dist y y') :=
        mul_le_mul_of_nonneg_left (hle.trans hd) (by positivity)
    _ = δ / 2 * ω.dist y y' := by field_simp

end WalkFamilies

end CoreLean
