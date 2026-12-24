/-
`lem:parameter-walks` of BALABAN_CORE.tex on the walks of the step: the bridge from the counts of `ParameterWalks`
to the walks `RWalk` and their parameters `walkParam` (`eq:parameter-operator`).

The cubes of `π_n` are the closed cells `cell a c` of the side `a = Ma_n` centred at the points `c` of the lattice
`Lat p a` of the torus (`paramCubes`), which overlap on their boundaries. They form a system of cubes in the sense
of `ParamWalks.CubeSys` (`closedSys`): a box of the half-side `ρ` with `2ρ < ja` meets at most `(j + 1)⁴` of them,
since in each coordinate the centres of the cells which meet it lie within `ρ + a/2` of the centre of the box, and an
interval of the length `2ρ + a < (j + 1)a` contains at most `j + 1` multiples of `a` (`closed_ball_card`).
-/
module

public import CoreLean.ParameterWalks
public import CoreLean.SequencesTorus
public import CoreLean.WalkProductDist
public import CoreLean.BlockWalksLong
public import CoreLean.SeqDomFine

@[expose] public section

open Finset
open scoped Classical ENNReal

noncomputable section

namespace CoreLean

namespace ParamWalks

open Lattices

variable {p : ℝ}

/-- In one coordinate: a point of the lattice of the spacing `a` within the circle distance `r` of `y`, with
`2r < (j + 1)a`, is `(⌈(x - r)/a⌉ + i)a` for some `i ≤ j`, where `x` is a lift of `y`. -/
lemma latC_near {a : ℝ} {K : ℕ} (ha : 0 < a) (hp : p = K * a) {x : ℝ} {t : AddCircle p} (ht : t ∈ LatC p a)
    {r : ℝ} {j : ℕ} (hr : 2 * r < (j + 1) * a) (htx : ‖t - (x : AddCircle p)‖ ≤ r) :
    ∃ i ∈ range (j + 1), t = (((⌈(x - r) / a⌉ + (i : ℤ) : ℤ) : ℝ) * a : ℝ) := by
  obtain ⟨n, rfl⟩ := ht
  -- a lift `τ` of `t` with `|τ - x| = ‖t - x‖`
  obtain ⟨τ, hτ, hτx⟩ := exists_close_lift (p := p) (fun _ : Fin 4 => x) (fun _ => (((n : ℝ) * a : ℝ) : AddCircle p))
  have hτ0 : ((τ 0 : ℝ) : AddCircle p) = (((n : ℝ) * a : ℝ) : AddCircle p) := congrFun hτ 0
  have hd : |τ 0 - x| ≤ r := by rw [hτx 0]; exact htx
  -- `τ` is a multiple of `a`: `τ = n'a` with `n' = n + kK`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k • p = τ 0 - (n : ℝ) * a := by
    rw [← AddCircle.coe_eq_zero_iff, AddCircle.coe_sub, hτ0, sub_self]
  set n' : ℤ := n + k * K
  have hn' : τ 0 = (n' : ℝ) * a := by
    simp only [n', zsmul_eq_mul, hp] at hk ⊢
    push_cast
    linarith
  -- `(x - r)/a ≤ n' ≤ (x + r)/a`
  rw [hn'] at hd
  have h1 : (x - r) / a ≤ n' := by
    rw [div_le_iff₀ ha]; linarith [neg_abs_le ((n' : ℝ) * a - x)]
  have h2 : (n' : ℝ) ≤ (x + r) / a := by
    rw [le_div_iff₀ ha]; linarith [le_abs_self ((n' : ℝ) * a - x)]
  have hc : ⌈(x - r) / a⌉ ≤ n' := Int.ceil_le.mpr h1
  have hc' : (x - r) / a ≤ ⌈(x - r) / a⌉ := Int.le_ceil _
  have hlt : ((n' - ⌈(x - r) / a⌉ : ℤ) : ℝ) < j + 1 := by
    have : (x + r) / a - (x - r) / a < j + 1 := by
      rw [← sub_div, div_lt_iff₀ ha]; linarith
    push_cast; linarith
  have hlt' : n' - ⌈(x - r) / a⌉ < j + 1 := by exact_mod_cast hlt
  refine ⟨(n' - ⌈(x - r) / a⌉).toNat, mem_range.mpr (by omega), ?_⟩
  have e : ⌈(x - r) / a⌉ + (((n' - ⌈(x - r) / a⌉).toNat : ℕ) : ℤ) = n' := by omega
  rw [e, ← hn', ← hτ0]

/-- **The box bound for the closed cells**: a set within the `ℓ^∞`-distance `ρ` of `y`, with `2ρ < ja`, meets at most
`(j + 1)⁴` of the closed cells of the side `a` centred at the lattice points. -/
lemma closed_ball_card {a : ℝ} {K : ℕ} (hK : 0 < K) (ha : 0 < a) (hp : p = K * a) (y : Tor p) {ρ : ℝ} {j : ℕ}
    (hρ : 2 * ρ < j * a) (S : Set (Tor p)) (hS : ∀ z ∈ S, ∀ ν, ‖z ν - y ν‖ ≤ ρ) :
    (univ.filter fun c : (lat_finite hK hp).toFinset => ∃ z ∈ S, z ∈ cell a c.1).card ≤ (j + 1) ^ 4 := by
  choose u hu using fun ν => QuotientAddGroup.mk_surjective (y ν)
  set x : Fin 4 → ℝ := u
  have hx : projT p x = y := funext hu
  set r := ρ + a / 2
  have hr : 2 * r < (j + 1) * a := by simp only [r]; linarith
  set T : Fin 4 → Finset ℤ := fun ν => (range (j + 1)).image fun i : ℕ => ⌈(x ν - r) / a⌉ + (i : ℤ)
  set F : (Fin 4 → ℤ) → Tor p := fun n ν => (((n ν : ℝ) * a : ℝ) : AddCircle p)
  have hsub : (univ.filter fun c : (lat_finite hK hp).toFinset => ∃ z ∈ S, z ∈ cell a c.1).map
      (Function.Embedding.subtype _) ⊆ (Fintype.piFinset T).image F := by
    intro c hc
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype] at hc
    obtain ⟨c', ⟨z, hz, hzc⟩, rfl⟩ := hc
    have hcL : (c' : Tor p) ∈ Lat p a := (Set.Finite.mem_toFinset _).mp c'.2
    have key : ∀ ν, ∃ i ∈ range (j + 1),
        (c' : Tor p) ν = (((⌈(x ν - r) / a⌉ + (i : ℤ) : ℤ) : ℝ) * a : ℝ) := fun ν => by
      refine latC_near ha hp (hcL ν) hr ?_
      have h1 : ‖(c' : Tor p) ν - z ν‖ ≤ a / 2 := by
        rw [norm_sub_rev]
        exact (norm_le_pi_norm (z - (c' : Tor p)) ν).trans (mem_cell.mp hzc)
      have h2 := hS z hz ν
      have hyν : (x ν : AddCircle p) = y ν := congrFun hx ν
      rw [hyν]
      calc ‖(c' : Tor p) ν - y ν‖ ≤ ‖(c' : Tor p) ν - z ν‖ + ‖z ν - y ν‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ r := by simp only [r]; linarith
    choose i hi hci using key
    rw [mem_image]
    exact ⟨fun ν => ⌈(x ν - r) / a⌉ + (i ν : ℤ),
      Fintype.mem_piFinset.mpr fun ν => mem_image.mpr ⟨i ν, hi ν, rfl⟩, funext fun ν => (hci ν).symm⟩
  calc (univ.filter fun c : (lat_finite hK hp).toFinset => ∃ z ∈ S, z ∈ cell a c.1).card
      = ((univ.filter fun c : (lat_finite hK hp).toFinset => ∃ z ∈ S, z ∈ cell a c.1).map
          (Function.Embedding.subtype _)).card := (card_map _).symm
    _ ≤ ((Fintype.piFinset T).image F).card := card_le_card hsub
    _ ≤ (Fintype.piFinset T).card := card_image_le
    _ = ∏ ν, (T ν).card := Fintype.card_piFinset T
    _ ≤ ∏ _ν : Fin 4, (j + 1) := prod_le_prod fun ν _ => card_image_le.trans (by simp)
    _ = (j + 1) ^ 4 := by simp

/-- **The closed cells** of the side `a` centred at the points of the lattice `Lat p a`, `p = Ka`, as a system of
cubes. -/
def closedSys {a : ℝ} {K : ℕ} (hK : 0 < K) (ha : 0 < a) (hp : p = K * a) : CubeSys p where
  ι := (lat_finite hK hp).toFinset
  R z c := z ∈ cell a c.1
  M := a
  M_pos := ha
  ball y _ _ hρ S hS := closed_ball_card hK ha hp y hρ S hS

end ParamWalks

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

omit hD in
/-- The scales of the cubes of `𝒟` are at most the top layer `n` of the sequence, `Ω_{n+1} = ∅`. -/
lemma cube_scale_le (hD : GridDirichlet S hM hR ΩD) {n : ℕ} (hn : S.Ω (n + 1) = ∅) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) : (q.1 : ℕ) ≤ n := by
  obtain ⟨ε, hsub, -, -⟩ := hq
  by_contra h
  have hx := hsub (mem_gcube_self _ _ _)
  have hx' : projT (ellT S.L S.mT) _ ∈ S.Ω (n + 1) := S.Ω_anti (by omega) hx
  rw [hn] at hx'
  exact hx'

/-- Two sites of `□̃^r`, of the scale `j`, differ by at most `2(r + 1)M_wa_j` in each coordinate. -/
lemma enl_coord_le (q : Cube S hM hR) (r : ℕ) {x x' : Fine} (hx : x ∈ enl q r) (hx' : x' ∈ enl q r)
    (ν : Fin 4) : ‖S.ef x ν - S.ef x' ν‖ ≤ 2 * ((r : ℝ) + 1) * sM S q.1 := by
  have h1 : ‖S.ef x ν - cubeC hM hR (q := q) ν‖ ≤ ((r : ℝ) + 1) * sM S q.1 :=
    (norm_le_pi_norm (S.ef x - cubeC hM hR (q := q)) ν).trans (by rw [← dist_eq_norm]; exact hx)
  have h2 : ‖S.ef x' ν - cubeC hM hR (q := q) ν‖ ≤ ((r : ℝ) + 1) * sM S q.1 :=
    (norm_le_pi_norm (S.ef x' - cubeC hM hR (q := q)) ν).trans (by rw [← dist_eq_norm]; exact hx')
  calc ‖S.ef x ν - S.ef x' ν‖ ≤ ‖S.ef x ν - cubeC hM hR (q := q) ν‖ + ‖cubeC hM hR (q := q) ν - S.ef x' ν‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ((r : ℝ) + 1) * sM S q.1 := by rw [norm_sub_rev (cubeC hM hR (q := q) ν)]; linarith

variable {N : ℕ}

/-- The enlarged cubes `□̃_l^{r_l+9}` of a walk as subsets of the torus, indexed by `ℕ` (empty past the last cube). -/
def walkC (ω : RWalk hD RW) (l : ℕ) : Set Torus :=
  if h : l < ω.cubes.length then S.ef '' enl (ω.cubes[l]).1 ((ω.cubes[l]).2 + 9) else ∅

lemma walkC_of_lt (ω : RWalk hD RW) {l : ℕ} (h : l < ω.cubes.length) :
    walkC ω l = S.ef '' enl (ω.cubes[l]).1 ((ω.cubes[l]).2 + 9) := by
  simp only [walkC, h, ↓reduceDIte]

lemma length_pos (ω : RWalk hD RW) : 0 < ω.cubes.length := List.length_pos_iff.mpr ω.ne

/-- `X(ω)` of the cubes `walkC ω` is the image of the set `X(ω)` of sites. -/
lemma mem_Xω_walkC (ω : RWalk hD RW) (x : Torus) :
    x ∈ Xω (walkC ω) (ω.cubes.length - 1) ↔ ∃ z ∈ ω.X, S.ef z = x := by
  have h0 := length_pos ω
  constructor
  · rintro ⟨l, hl, hx⟩
    have hl' : l < ω.cubes.length := by omega
    rw [walkC_of_lt ω hl'] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, Set.mem_iUnion₂.mpr ⟨_, List.getElem_mem hl', hz⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨l, by omega, by rw [walkC_of_lt ω hl]; exact ⟨z, hzc, rfl⟩⟩

/-- The enlarged cubes of a walk have a coordinate diameter of at most `(20 + 2R_W)M_wa_n`. -/
lemma walkC_coord_le (ω : RWalk hD RW) {n : ℕ} (hn : S.Ω (n + 1) = ∅) {l : ℕ} {x x' : Torus}
    (hx : x ∈ walkC ω l) (hx' : x' ∈ walkC ω l) (ν : Fin 4) :
    ‖x ν - x' ν‖ ≤ 2 * ((RW : ℝ) + 10) * sM S n := by
  by_cases hl : l < ω.cubes.length
  · rw [walkC_of_lt ω hl] at hx hx'
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨z', hz', rfl⟩ := hx'
    have hmem := ω.mem _ (List.getElem_mem hl)
    have hj := cube_scale_le hD hn hmem.1
    have hr : ((ω.cubes[l].2 : ℕ) : ℝ) ≤ RW := by exact_mod_cast hmem.2
    have hsj : sM S (ω.cubes[l]).1.1 ≤ sM S n := sM_mono hj
    have hs0 : 0 < sM S (ω.cubes[l]).1.1 := sM_pos _
    refine (enl_coord_le _ _ hz hz' ν).trans ?_
    push_cast
    calc 2 * ((ω.cubes[l].2 : ℝ) + 9 + 1) * sM S (ω.cubes[l]).1.1
        ≤ 2 * ((RW : ℝ) + 10) * sM S (ω.cubes[l]).1.1 :=
          mul_le_mul_of_nonneg_right (by linarith) hs0.le
      _ ≤ 2 * ((RW : ℝ) + 10) * sM S n :=
          mul_le_mul_of_nonneg_left hsj (by positivity)
  · simp [walkC, hl] at hx

/-- The enlarged cubes of a walk are nonempty. -/
lemma walkC_nonempty (ω : RWalk hD RW) {l : ℕ} (hl : l ≤ ω.cubes.length - 1) : (walkC ω l).Nonempty := by
  have hl' : l < ω.cubes.length := by have := length_pos ω; omega
  rw [walkC_of_lt ω hl']
  obtain ⟨x, hx⟩ := exists_mem_enl hD (ω.mem _ (List.getElem_mem hl')).1 ((ω.cubes[l]).2 + 9)
  exact ⟨S.ef x, x, hx, rfl⟩

/-- The weight `a_n·d` of the weighted distance of the sequence, which dominates the `ℓ¹`-distance. -/
def wn (n : ℕ) (u v : Torus) : ℝ≥0∞ := ENNReal.ofReal (sp S.L S.k n) * wdist (S.toContSeq).D u v

/-- **`d_ω` in the two models**: the infimum `dω` of the continuum model, with the weight `a_n·d`, is at most
`a_n d_ω(y, y')`. -/
lemma dω_walkC_le (ω : RWalk hD RW) (n : ℕ) (y y' : Fine) :
    (dω (wn (S := S) n) (walkC ω) (ω.cubes.length - 1) (S.ef y) (S.ef y')).toReal ≤
      sp S.L S.k n * ω.dist y y' := by
  have h0 := length_pos ω
  have han : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  rw [ω.dist_eq, ← div_le_iff₀' han]
  refine le_csInf (ω.costs_nonempty y y') ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [div_le_iff₀' han]
  have hwd : ∀ u v : Fine, wdist (S.toContSeq).D (S.ef u) (S.ef v) = ENNReal.ofReal (S.dF u v) := fun u v =>
    (ENNReal.ofReal_toReal (wdist_ne_top _ _ _)).symm
  have hle : dω (wn (S := S) n) (walkC ω) (ω.cubes.length - 1) (S.ef y) (S.ef y') ≤
      ENNReal.ofReal (sp S.L S.k n * pathCost y y' ω.cubes.length z) := by
    refine iInf₂_le_of_le (fun l => S.ef (z l)) (fun l hl => ?_) ?_
    · have hl' : l < ω.cubes.length := by omega
      rw [walkC_of_lt ω hl']
      exact ⟨z l, hz l hl', rfl⟩
    · simp only [wn, hwd, ← mul_add, ← Finset.mul_sum]
      rw [ENNReal.ofReal_mul han.le]
      refine le_of_eq (congrArg (ENNReal.ofReal (sp S.L S.k n) * ·) ?_)
      unfold pathCost
      rw [ENNReal.ofReal_add (by have := S.dF_nonneg y (z 0); have := Finset.sum_nonneg fun l
            (_ : l ∈ Finset.range (ω.cubes.length - 1)) => S.dF_nonneg (z l) (z (l + 1)); linarith)
          (S.dF_nonneg _ _),
        ENNReal.ofReal_add (S.dF_nonneg _ _)
          (Finset.sum_nonneg fun l _ => S.dF_nonneg (z l) (z (l + 1))),
        ENNReal.ofReal_sum_of_nonneg fun l _ => S.dF_nonneg (z l) (z (l + 1))]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg han.le (pathCost_nonneg _ _ _ _)) hle

/-- **The parameter of a walk as a product over the cells of `π_n`**: `|s_ω|` is the product of `|s(Δ)|` over the cells
`Δ ∈ σ₀` of the system `closedSys` which meet `X(ω)`. -/
lemma norm_walkParam_eq {m n : ℕ} {K : ℕ} (hK : 0 < K) (ha : 0 < piSide (S := S) m n)
    (hp : ellT S.L S.mT = K * piSide (S := S) m n) (Yc : Set Torus) (s : Torus → ℂ) (ω : RWalk hD RW) :
    ‖walkParam m n Yc s ω‖ =
      ∏ c ∈ (univ.filter fun c : (closedSys hK ha hp).ι => c.1 ∈ paramCubes (S := S) m n Yc).filter
        (fun c => ∃ x ∈ Xω (walkC ω) (ω.cubes.length - 1), (closedSys hK ha hp).R x c), ‖s c.1‖ := by
  set A := {c | c ∈ paramCubes (S := S) m n Yc ∧ ∃ x ∈ ω.X, S.ef x ∈ cell (piSide (S := S) m n) c}
  have hA : A.Finite := (lat_finite hK hp).subset fun c hc => hc.1.1
  rw [walkParam, finprod_mem_eq_finite_toFinset_prod _ hA, norm_prod]
  refine Eq.trans ?_ (prod_map ((univ.filter fun c : (closedSys hK ha hp).ι => c.1 ∈ paramCubes (S := S) m n Yc).filter
    (fun c => ∃ x ∈ Xω (walkC ω) (ω.cubes.length - 1), (closedSys hK ha hp).R x c))
    (Function.Embedding.subtype fun x => x ∈ (lat_finite hK hp).toFinset) fun c => ‖s c‖)
  refine prod_congr ?_ fun _ _ => rfl
  ext c
  rw [Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨hc, x, hx, hxc⟩
    exact mem_map.mpr ⟨⟨c, (Set.Finite.mem_toFinset _).mpr hc.1⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc⟩, S.ef x, (mem_Xω_walkC ω _).mpr ⟨x, hx, rfl⟩, hxc⟩, rfl⟩
  · intro h
    obtain ⟨c', hc', rfl⟩ := mem_map.mp h
    obtain ⟨hc1, x, hx, hxc⟩ := mem_filter.mp hc'
    obtain ⟨z, hz, rfl⟩ := (mem_Xω_walkC ω x).mp hx
    exact ⟨(mem_filter.mp hc1).2, z, hz, hxc⟩

variable (hD) in
/-- **`lem:parameter-walks`** (core l. 9702) on the walks of the step: for a walk `ω` of cubes of `𝒟` with radii at most
`R_W`, the cubes `π_n` of the side `Ma_n`, `M = L^m ≥ (20 + 2R_W)LM_w`, `L > 4`, the top layer `n` of the sequence,
`κ₁ ≥ 0`, `δ > 0`, `δM ≥ 2¹⁴κ₁`, and `|s(Δ)| ≤ e^{κ₁}` on `σ₀`,
`|s_ω| ≤ e^{16κ₁}e^{δ d_ω(y, y')/2}`. -/
theorem parameter_walks_T (h4L : 4 < S.L) {m n : ℕ} (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m)
    (hn : S.Ω (n + 1) = ∅) (hmn : m + n ≤ S.mT + S.k) (Yc : Set Torus) (s : Torus → ℂ) {κp δ : ℝ}
    (hκ : 0 ≤ κp) (hδ : 0 < δ) (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m)
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κp) (ω : RWalk hD RW) (y y' : Fine) :
    ‖walkParam m n Yc s ω‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * ω.dist y y') := by
  have han : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have hLm : (0 : ℝ) < ((S.L ^ m : ℕ) : ℝ) := by have := S.Lpos; positivity
  have ha : 0 < piSide (S := S) m n := mul_pos hLm han
  have hK : 0 < 2 * S.L ^ (S.mT + S.k - (m + n)) := by have := S.Lpos; positivity
  have hp : ellT S.L S.mT = ((2 * S.L ^ (S.mT + S.k - (m + n)) : ℕ) : ℝ) * piSide (S := S) m n :=
    RetainedSmallField.ellT_eq_gridSide S hmn
  -- the weight `a_n d` dominates the `ℓ¹`-distance
  have hw1 : ∀ u v, ENNReal.ofReal (dist1 u v) ≤ wn (S := S) n u v := fun u v => by
    have := dist1_le_mul_wdist (S.toContSeq).D (n := n) (by rw [D_Ω]; exact hn) u v
    rwa [D_a] at this
  have hwt : ∀ u v, wn (S := S) n u v ≠ ⊤ := fun u v =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wdist_ne_top _ _ _)
  -- the enlarged cubes are small against the side `Ma_n`
  have hsM : 0 < sM S n := sM_pos n
  have hε : 0 ≤ 2 * ((RW : ℝ) + 10) * sM S n := by positivity
  have hεM : 4 * (2 * ((RW : ℝ) + 10) * sM S n) < (closedSys hK ha hp).M := by
    change 4 * (2 * ((RW : ℝ) + 10) * sM S n) < ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n
    have h1 : ((20 + 2 * RW) * S.L * S.L ^ S.mM : ℕ) ≤ ((S.L ^ m : ℕ) : ℝ) := by exact_mod_cast hMw
    have h4 : (4 : ℝ) < S.L := by exact_mod_cast h4L
    have hW : (0 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by have := S.Lpos; positivity
    have h2 : 4 * (2 * ((RW : ℝ) + 10)) * ((S.L ^ S.mM : ℕ) : ℝ) < ((S.L ^ m : ℕ) : ℝ) := by
      push_cast at h1 hW ⊢
      have hRW : (0 : ℝ) < 20 + 2 * RW := by positivity
      have h3 : 4 * ((20 + 2 * (RW : ℝ)) * (S.L : ℝ) ^ S.mM) < (S.L : ℝ) * ((20 + 2 * (RW : ℝ)) * (S.L : ℝ) ^ S.mM) :=
        mul_lt_mul_of_pos_right h4 (mul_pos hRW hW)
      nlinarith
    unfold sM
    calc 4 * (2 * ((RW : ℝ) + 10) * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n))
        = 4 * (2 * ((RW : ℝ) + 10)) * ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by ring
      _ < ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n := mul_lt_mul_of_pos_right h2 han
  -- the rate in the continuum model
  have hδ' : 0 < δ / sp S.L S.k n := div_pos hδ han
  have hδM' : 2 ^ 14 * κp ≤ δ / sp S.L S.k n * (closedSys hK ha hp).M := by
    change 2 ^ 14 * κp ≤ δ / sp S.L S.k n * (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n)
    rw [show δ / sp S.L S.k n * (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) = δ * (S.L : ℝ) ^ m by
      push_cast; field_simp]
    exact hδM
  have hs' : ∀ c ∈ univ.filter (fun c : (closedSys hK ha hp).ι => c.1 ∈ paramCubes (S := S) m n Yc),
      ‖s c.1‖ ≤ Real.exp κp := fun c hc => hs c.1 (mem_filter.mp hc).2
  have key := parameter_walks (wn (S := S) n) hw1 hwt (closedSys hK ha hp) (walkC ω) (ω.cubes.length - 1) hε hεM
    (fun l _ x hx x' hx' ν => walkC_coord_le ω hn hx hx' ν) (fun l hl => walkC_nonempty ω hl) (S.ef y) (S.ef y')
    _ (fun c => s c.1) hκ hδ' hδM' hs'
  rw [norm_walkParam_eq hK ha hp]
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
  have hd := dω_walkC_le ω n y y'
  calc δ / sp S.L S.k n / 2 * (dω (wn (S := S) n) (walkC ω) (ω.cubes.length - 1) (S.ef y) (S.ef y')).toReal
      ≤ δ / sp S.L S.k n / 2 * (sp S.L S.k n * ω.dist y y') :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = δ / 2 * ω.dist y y' := by field_simp

end WalkFamilies

end CoreLean
