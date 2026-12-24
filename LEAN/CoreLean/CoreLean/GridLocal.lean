module

public import CoreLean.GridPerm
public import CoreLean.GridBlocks
public import CoreLean.GridCells

@[expose] public section

/-! # The local sequences of the cubes under grid maps

For a cube `□` of level `j ≤ n` whose reference site and site below the centre lie in `X`, and its image `τ□`, the local
sequences `cubeSpec` of `□` and `τ□` have the same radii (`cubeSpec_rhoI`), and their scales agree at `x` and `τx`
(`cubeSpec_sc_map`): the offsets of the sites from the centres are carried (`GridMap.ciSite_cubeMap`,
`GridMap.valMinAbs_sub`), and so are the offsets in the cells (`GridMap.rres_map`). -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies

variable {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **The radii of the local sequences of two settings with the same `L`, `k`, `m_M` agree.** -/
lemma cubeSpec_rhoI (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM) {e m' r : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ T.mM) (heM' : e + 1 ≤ T'.mM) {j : ℕ} (hj : j ≤ T.k) (hj' : j ≤ T'.k)
    (c : Tor (ellT T.L T.mT)) (c' : Tor (ellT T'.L T'.mT)) (i : ℕ) :
    rhoI (cubeSpec T' e m' r hme heM' j hj' c') i = rhoI (cubeSpec T e m' r hme heM j hj c) i := by
  simp only [rhoI, cubeSpec, sM, hL, hk, hmM]
  by_cases h : i ≤ j <;> simp [h]

/-- The site below the centre of a cube is `c_I`. -/
lemma ciSite_apply (q : (WalkBridge.toScales T hM hR).Idx) (ν : Fin 4) :
    ciSite q ν = ((cubeCI hM hR q ν : ℤ) : ZMod (SequenceAverages.N0 T)) := rfl

/-- **The scales of the local sequences of a cube and of its image agree at `x` and `τx`.** -/
theorem cubeSpec_sc_map (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    {e m' r : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM) (heM' : e + 1 ≤ T'.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hqn : (q.1 : ℕ) ≤ n) (hjk : (q.1 : ℕ) + 1 ≤ T.k)
    (hj : (q.1 : ℕ) ≤ T.k) (hj' : (q.1 : ℕ) ≤ T'.k)
    (href : refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ∈ X) (hci : ciSite q ∈ X)
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X)
    (hΩ : ∀ i, (q.1 : ℕ) ≤ i → i ≤ (q.1 : ℕ) + 1 → (T'.ef (τ.map x) ∈ T'.Ω i ↔ T.ef x ∈ T.Ω i))
    (hρ : ∀ i, i ≤ (q.1 : ℕ) + 1 → rhoI (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))) i +
      ((T.L ^ m' : ℕ) : ℝ) * sp T.L T.k i / 2 ≤ ellT T.L T.mT / 2)
    (hρ' : ∀ i, i ≤ (q.1 : ℕ) + 1 → rhoI (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))) i +
      ((T.L ^ m' : ℕ) : ℝ) * sp T.L T.k i / 2 ≤ ellT T'.L T'.mT / 2)
    (hsm : ∀ i, i ≤ (q.1 : ℕ) + 1 → ∀ μ, |(((x μ - ciSite q μ).valMinAbs - rres T m' i x μ : ℤ) : ℝ) - 1 / 2| *
      eta T.L T.k ≤ ellT T.L T.mT / 2)
    (hsm' : ∀ i, i ≤ (q.1 : ℕ) + 1 → ∀ μ, |(((x μ - ciSite q μ).valMinAbs - rres T m' i x μ : ℤ) : ℝ) - 1 / 2| *
      eta T.L T.k ≤ ellT T'.L T'.mT / 2) :
    ((cubeSpec T' e m' r hme heM' q.1 hj'
        (cubeC hM' hR' (q := τ.cubeMap (hM' := hM') (hR' := hR') hk q))).toSeqDom).toDomSeq.sc (τ.map x) =
      ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom).toDomSeq.sc x := by
  have hlev : ((τ.cubeMap (hM' := hM') (hR' := hR') hk q).1 : ℕ) = q.1 := rfl
  have hcc := τ.ciSite_cubeMap (hM' := hM') (hR' := hR') hk hL hmM q (by omega) href hci
  refine sc_eq_of_Ωl_iff hk _ _ x (τ.map x) (mem_Ωl_map τ.σ hk hL _ _ rfl rfl
    (cubeSpec_rhoI hk hL hmM hme heM heM' hj hj' _ _) (by exact hjk) (by show m' ≤ T.mM; omega)
    (by show m' ≤ T'.mM; omega) x (τ.map x) (cubeCI hM hR q) (cubeCI hM' hR' (τ.cubeMap hk q))
    (cubeC_eq hM hR q) (cubeC_eq hM' hR' (τ.cubeMap hk q)) (fun μ => ?_) (fun i hi μ => ?_) hΩ hρ hρ' hsm hsm')
  · -- the offsets from the centres
    rw [← ciSite_apply, ← ciSite_apply, hcc, τ.valMinAbs_sub hx hci μ]
  · -- the offsets in the cells
    have hi2 : i ≤ (q.1 : ℕ) + 1 := hi
    have hm1 : m' + 1 ≤ T.mM := by omega
    have hi' : m' + i ≤ T.mM + n + 1 := by omega
    refine τ.rres_map hL hx (pow_dvd_pow _ hi') ?_ ?_ μ
    · rw [SequenceAverages.N0_eq]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ (by have := T.mM_le; omega)) _
    · rw [SequenceAverages.N0_eq, hL]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ (by have := T'.mM_le; omega)) _

/-- Equal coordinate norms, up to a permutation, give equal norms in `Tor`. -/
lemma norm_eq_of_coord {p p' : ℝ} {a : Tor p} {b : Tor p'} (σ : Equiv.Perm (Fin 4))
    (h : ∀ μ, ‖a (σ μ)‖ = ‖b μ‖) : ‖a‖ = ‖b‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (σ.forall_congr_right.1 fun μ =>
      (h μ).le.trans (norm_le_pi_norm b μ)))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => (h μ).symm.le.trans (norm_le_pi_norm a (σ μ)))

/-- **A grid map preserves the distances to the centres of the cubes.** -/
theorem GridMap.dist_cubeC_map (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hq : (q.1 : ℕ) ≤ n + 1)
    (href : refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ∈ X) (hci : ciSite q ∈ X)
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X) :
    dist (T'.ef (τ.map x)) (cubeC hM' hR' (q := τ.cubeMap (hM' := hM') (hR' := hR') hk q)) =
      dist (T.ef x) (cubeC hM hR (q := q)) := by
  have hcc := τ.ciSite_cubeMap (hM' := hM') (hR' := hR') hk hL hmM q hq href hci
  rw [dist_eq_norm, dist_eq_norm]
  refine norm_eq_of_coord τ.σ fun μ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, cubeC_eq, cubeC_eq, norm_site_sub_half, norm_site_sub_half, ← ciSite_apply,
    ← ciSite_apply, hcc, τ.valMinAbs_sub hx hci μ, hL, hk]

open Classical in
/-- **The transport of functions on a set `Y` as a linear map** (the value `0` off `τ(Y ∩ X)`). -/
def GridMap.transportL {N : ℕ} (τ : GridMap T T' n X) (Y : Set (Site (SequenceAverages.N0 T))) :
    (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ) where
  toFun f := τ.transport Y 0 f
  map_add' f g := by
    funext y
    simp only [GridMap.transport, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext y
    simp only [GridMap.transport, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

lemma GridMap.transportL_apply {N : ℕ} (τ : GridMap T T' n X) (Y : Set (Site (SequenceAverages.N0 T)))
    (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    τ.transportL Y f = τ.transport Y 0 f := rfl

/-- The transport at the image of a site of `X ∩ Y`. -/
lemma GridMap.transportL_map_mem {N : ℕ} (τ : GridMap T T' n X) {Y : Set (Site (SequenceAverages.N0 T))}
    (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) {z : Site (SequenceAverages.N0 T)} (hX : z ∈ X)
    (hY : z ∈ Y) : τ.transportL Y f (τ.map z) = f z :=
  τ.transport_map 0 f hY hX

/-- The transport vanishes at the image of a site of `X` off `Y`. -/
lemma GridMap.transportL_map_nmem {N : ℕ} (τ : GridMap T T' n X) {Y : Set (Site (SequenceAverages.N0 T))}
    (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) {z : Site (SequenceAverages.N0 T)} (hX : z ∈ X)
    (hY : z ∉ Y) : τ.transportL Y f (τ.map z) = 0 := by
  classical
  rw [GridMap.transportL_apply]
  unfold GridMap.transport
  have hn : ¬ ∃ x, x ∈ Y ∩ X ∧ τ.map x = τ.map z := by
    rintro ⟨x, ⟨hxY, hxX⟩, hxz⟩
    exact hY (τ.injOn hxX hX hxz ▸ hxY)
  rw [dite_eq_right_of_eq_false (eq_false hn)]

/-- The transport vanishes off the image of `X ∩ Y`. -/
lemma GridMap.transportL_nmem {N : ℕ} (τ : GridMap T T' n X) {Y : Set (Site (SequenceAverages.N0 T))}
    (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) {y : Site (SequenceAverages.N0 T')}
    (hy : ¬ ∃ x, x ∈ Y ∩ X ∧ τ.map x = y) : τ.transportL Y f y = 0 := by
  classical
  rw [GridMap.transportL_apply]
  unfold GridMap.transport
  rw [dite_eq_right_of_eq_false (eq_false hy)]

section Compressed

open CompressedInverse SmallFieldDecay

/-- **A grid map carries compressed inverses on a set**: if `Ω ⊆ X` maps onto `Ω'` and the operators agree at the
sites of `Ω` and their images on the functions supported in `Ω`, the transport on `Ω` carries the compressed inverse
of `T` to that of `T'`. -/
theorem GridMap.cinv_map {N : ℕ} (τ : GridMap T T' n X) {Ω : Set (Site (SequenceAverages.N0 T))}
    {Ω' : Set (Site (SequenceAverages.N0 T'))} (hΩX : Ω ⊆ X) (hΩmap : ∀ x ∈ Ω, τ.map x ∈ Ω')
    (hΩ' : ∀ y ∈ Ω', ∃ x ∈ Ω, τ.map x = y)
    {Top : Module.End ℂ (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)}
    {Top' : Module.End ℂ (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)}
    (hpt : ∀ x ∈ Ω, ∀ v, Top' (τ.transportL Ω (piD Ω v)) (τ.map x) = Top (piD Ω v) x)
    (hK : IsUnit (ckern (piD Ω) Top)) (hK' : IsUnit (ckern (piD Ω') Top'))
    (g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    τ.transportL Ω (cinv (piD Ω) Top g) = cinv (piD Ω') Top' (τ.transportL Ω g) := by
  -- the transport off the image of `Ω` vanishes
  have hoff : ∀ (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) (y : Site (SequenceAverages.N0 T')),
      y ∉ Ω' → τ.transportL Ω f y = 0 := fun f y hy =>
    τ.transportL_nmem f fun ⟨x, ⟨hxΩ, _⟩, hxy⟩ => hy (hxy ▸ hΩmap x hxΩ)
  refine cinv_intertwine (τ.transportL Ω) (piD_idem Ω) (piD_idem Ω') hK hK' (fun v => ?_) (fun v => ?_) g
  · funext y
    rw [piD_apply]
    split_ifs with hy
    · obtain ⟨x, hx, rfl⟩ := hΩ' y hy
      rw [τ.transportL_map_mem _ (hΩX hx) hx, τ.transportL_map_mem _ (hΩX hx) hx, piD_apply, ite_eq_left_of_eq_true _ _ (eq_true hx)]
    · exact hoff _ y hy
  · funext y
    rw [piD_apply]
    split_ifs with hy
    · obtain ⟨x, hx, rfl⟩ := hΩ' y hy
      rw [hpt x hx v, τ.transportL_map_mem _ (hΩX hx) hx, piD_apply, ite_eq_left_of_eq_true _ _ (eq_true hx)]
    · exact (hoff _ y hy).symm

end Compressed

section Boxes

open LatticePaths SmallFieldDecay

/-- The transport on `Ω` of the restriction to `Ω` takes at `τ(z)`, `z ∈ X`, the value of the restriction at `z`. -/
lemma GridMap.transportL_piD {N : ℕ} (τ : GridMap T T' n X) (Ω : Set (Site (SequenceAverages.N0 T)))
    (v : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) {z : Site (SequenceAverages.N0 T)} (hz : z ∈ X) :
    τ.transportL Ω (piD Ω v) (τ.map z) = piD Ω v z := by
  by_cases hzΩ : z ∈ Ω
  · exact τ.transportL_map_mem _ hz hzΩ
  · rw [τ.transportL_map_nmem _ hz hzΩ, piD_apply, ite_eq_right_of_eq_false _ _ (eq_false hzΩ)]

/-- **The configurations `𝐔` and `𝐔'` correspond at the site `x` under the grid map `τ`**: `𝐔'_{σ(μ)}(τx) = 𝐔_μ(x)`, and, unless
the permutation `σ` of the directions is trivial, the transports of the averages of `𝐔` from `x` of the levels up to the
scale of `x`, where they read `𝐔` in `X` only, do not depend on the first path. -/
def GridMap.CorrAt {N : ℕ} (τ : GridMap T T' n X) (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
    (x : Site (SequenceAverages.N0 T)) : Prop :=
  (∀ μ, U' (τ.σ μ) (τ.map x) = U μ x) ∧ (τ.σ = 1 ∨ SGoodOn X U x (T.toDomSeq.sc x + 1))

/-- **Configurations related by a grid map on a box agree on the boxes** around a site and its image. -/
lemma GridMap.agreeP_of_box {N : ℕ} (τ : GridMap T T' n X) {U : Config N (SequenceAverages.N0 T)}
    {U' : Config N (SequenceAverages.N0 T')} {y : Site (SequenceAverages.N0 T)} (hy : y ∈ X) {R : ℕ}
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ X ∧ τ.CorrAt U U' (ofs y w))
    (hR : 2 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hR' : 2 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ)) :
    AgreeP τ.σ U U' y (τ.map y) R := by
  intro w hw μ
  obtain ⟨hX, hU⟩ := hbox w hw
  rw [← τ.map_ofs hy hX (fun i => by have := hw i; omega) (fun i => by have := hw i; omega)]
  exact hU.1 μ

end Boxes

section LocalOperator

open LatticePaths SmallFieldDecay SmallFieldBlocks

/-- The block centre lies within `half` of the site: `|vma(cen x - x)| ≤ half`. -/
lemma abs_vma_cen_sub {N0 : ℕ} [NeZero N0] (L j : ℕ) (hodd : 2 * Blocks.half L j + 1 = L ^ j)
    (hh : 2 * (Blocks.half L j : ℤ) < (N0 : ℤ)) (x : Site N0) (i : Fin 4) :
    |(Blocks.cen L j x i - x i).valMinAbs| ≤ (Blocks.half L j : ℤ) := by
  have hlt := Nat.mod_lt ((x i).val + Blocks.half L j) (show 0 < L ^ j by omega)
  have e : Blocks.cen L j x i - x i =
      (((Blocks.half L j : ℤ) - (((x i).val + Blocks.half L j) % L ^ j : ℕ) : ℤ) : ZMod N0) := by
    show Blocks.cen1 L j (x i) - x i = _
    rw [cen1_eq_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    ring
  rw [e]
  generalize ((x i).val + Blocks.half L j) % L ^ j = r at hlt ⊢
  rw [Blocks.valMinAbs_intCast (by omega) (by omega), abs_le]
  constructor <;> omega

/-- **The scales of a local sequence are at most `j + 1`.** -/
lemma localSc_le (D : LocalSpec T) (x : Site (SequenceAverages.N0 T)) : (D.toSeqDom).toDomSeq.sc x ≤ D.j + 1 := by
  by_contra h
  push Not at h
  have hm := (D.toSeqDom).toDomSeq.mem_sc x
  change T.ef x ∈ D.Ωl ((D.toSeqDom).toDomSeq.sc x) at hm
  rw [D.Ωl_of_ne (by omega), D.tgt_gt h] at hm
  exact Set.notMem_empty _ (cellUnion_subset _ _ hm)

/-- **The operators `Δ'_𝖺(𝐔)` of two local sequences agree at `x` and `τ(x)`** on functions `f`, `f'` with
`f'(τz) = f(z)` on the box of the radius `R ≥ 2 half + radW + 1` around `x`, when the scales agree at `x` and `τ(x)` and
the configurations are related by `τ` on the box. -/
theorem local_DeltaS_pt_gen {N : ℕ} (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (D : LocalSpec T)
    (D' : LocalSpec T') (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
    (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)
    (f' : Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X)
    (hsc : (D'.toSeqDom).toDomSeq.sc (τ.map x) = (D.toSeqDom).toDomSeq.sc x)
    (hscn : (D.toSeqDom).toDomSeq.sc x ≤ T.mM + n + 1) (R : ℕ)
    (hscT : ∀ z, (D.toSeqDom).toDomSeq.sc z ≤ T.toDomSeq.sc z)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs x w ∈ X ∧ τ.CorrAt U U' (ofs x w))
    (hff : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → f' (τ.map (ofs x w)) = f (ofs x w))
    (hR : 2 * (Blocks.half T.L ((D.toSeqDom).toDomSeq.sc x) : ℤ) +
      (radW (SequenceAverages.hS T) ((D.toSeqDom).toDomSeq.sc x) : ℤ) + 1 ≤ (R : ℤ))
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ)) :
    DeltaS (D'.toSeqDom).toDomSeq U' (SFBounds.Wf D'.toSeqDom U') f' (τ.map x) =
      DeltaS (D.toSeqDom).toDomSeq U (SFBounds.Wf D.toSeqDom U) f x := by
  set j' := (D.toSeqDom).toDomSeq.sc x with hj'
  have hodd : 2 * Blocks.half T.L j' + 1 = T.L ^ j' := Blocks.two_half_add_one T.L_odd _
  have hR0 : (0 : ℤ) ≤ (radW (SequenceAverages.hS T) j' : ℤ) := by positivity
  have hhalf : 2 * (Blocks.half T.L j' : ℤ) < (SequenceAverages.N0 T : ℤ) := by omega
  -- the boxes around `x`
  have hsmall : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → (∀ i, 2 * |w i| < (SequenceAverages.N0 T : ℤ)) ∧
      ∀ i, 2 * |w i| < (SequenceAverages.N0 T' : ℤ) := fun w hw =>
    ⟨fun i => by have := hw i; have := abs_nonneg (w i); omega,
      fun i => by have := hw i; have := abs_nonneg (w i); omega⟩
  have hmap : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → τ.map (ofs x w) = ofs (τ.map x) (w ∘ τ.σ.symm) := fun w hw =>
    τ.map_ofs hx (hbox w hw).1 (hsmall w hw).1 (hsmall w hw).2
  -- the block centre of `x` and its image
  set b : Site (SequenceAverages.N0 T) := bc (D.toSeqDom).toDomSeq x with hb
  have hbcen : b = Blocks.cen T.L j' x := rfl
  set o : Fin 4 → ℤ := fun i => (b i - x i).valMinAbs with ho
  have hob : ∀ i, |o i| ≤ (Blocks.half T.L j' : ℤ) := fun i => by
    show |(b i - x i).valMinAbs| ≤ _
    rw [hbcen]
    exact abs_vma_cen_sub T.L j' hodd hhalf x i
  have hbco : b = ofs x o := ofs_vma x b
  have hoR : ∀ i, |o i| ≤ (R : ℤ) := fun i => by have := hob i; omega
  have hbcX : b ∈ X := by rw [hbco]; exact (hbox o hoR).1
  have hbc : bc (D'.toSeqDom).toDomSeq (τ.map x) = τ.map b := by
    show Blocks.cen T'.L ((D'.toSeqDom).toDomSeq.sc (τ.map x)) (τ.map x) = τ.map (Blocks.cen T.L j' x)
    rw [hsc, hL]
    refine (τ.map_cen (pow_dvd_pow _ hscn) ?_ ?_ hhalf hodd hx hbcX).symm
    · have h1 : j' ≤ T.k := (D.toSeqDom).toDomSeq.sc_le x
      rw [SequenceAverages.N0_eq]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
    · have h1 : j' ≤ T.k := (D.toSeqDom).toDomSeq.sc_le x
      rw [SequenceAverages.N0_eq, hL]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  -- the boxes around the block centre
  have hob2 : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ) - Blocks.half T.L j') → ∀ i, |(o + w) i| ≤ (R : ℤ) :=
    fun w hw i => by
      rw [Pi.add_apply]
      have := hob i
      have := hw i
      exact (abs_add_le _ _).trans (by omega)
  have hboxb : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ) - Blocks.half T.L j') →
      ofs b w ∈ X ∧ τ.CorrAt U U' (ofs b w) := fun w hw => by
    rw [hbco, ofs_ofs]
    exact hbox (o + w) (hob2 w hw)
  have hsmb : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ) - Blocks.half T.L j') →
      (∀ i, 2 * |w i| < (SequenceAverages.N0 T : ℤ)) ∧ ∀ i, 2 * |w i| < (SequenceAverages.N0 T' : ℤ) := fun w hw =>
    ⟨fun i => by have := hw i; have := abs_nonneg (w i); omega,
      fun i => by have := hw i; have := abs_nonneg (w i); omega⟩
  have hA : AgreeP τ.σ U U' b (τ.map b) (radW (SequenceAverages.hS T) j') :=
    τ.agreeP_of_box hbcX (fun w hw => hboxb w fun i => by have := hw i; omega) (by omega) (by omega)
  -- the scales of the block centres
  have hscb : (D.toSeqDom).toDomSeq.sc b = j' := sc_bc _ x
  have hlat : Blocks.InLat T.L ((D.toSeqDom).toDomSeq.sc b) b := inLat_bc (S := (D.toSeqDom).toDomSeq) x
  have hkb : (D.toSeqDom).toDomSeq.sc b ≤ T.k := (D.toSeqDom).toDomSeq.sc_le b
  have hkb' : (D.toSeqDom).toDomSeq.sc b ≤ T'.k := by rw [hk]; exact hkb
  have hA' : AgreeP τ.σ U U' b (τ.map b) (radW (SequenceAverages.hS T) ((D.toSeqDom).toDomSeq.sc b)) := by
    rw [hscb]; exact hA
  -- the block centre of `τ(x)`, its scale, and the configurations around it
  have hscy : (D'.toSeqDom).toDomSeq.sc (bc (D'.toSeqDom).toDomSeq (τ.map x)) = (D.toSeqDom).toDomSeq.sc b :=
    (sc_bc _ _).trans (hsc.trans hscb.symm)
  have hlaty := inLat_bc (S := (D'.toSeqDom).toDomSeq) (τ.map x)
  have hAy : AgreeP τ.σ U U' b (bc (D'.toSeqDom).toDomSeq (τ.map x))
      (radW (SequenceAverages.hS T) ((D.toSeqDom).toDomSeq.sc b)) := fun w hw μ =>
    (congrArg (U' (τ.σ μ)) (congrArg (fun a => ofs a (w ∘ τ.σ.symm)) hbc)).trans (hA' w hw μ)
  have hgb : τ.σ = 1 ∨ ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (Blocks.half T.L ((D.toSeqDom).toDomSeq.sc b) : ℤ)) →
      SGood T U (ofs b w) ((D.toSeqDom).toDomSeq.sc b) := by
    refine or_iff_not_imp_left.2 fun hσ w hw => ?_
    rw [hscb] at hw ⊢
    exact (((hboxb w fun i => (hw i).trans (by omega)).2.2).resolve_left hσ).sgood
      ((sc_ofs_bc (D.toSeqDom).toDomSeq x w hw).symm.le.trans ((hscT _).trans (Nat.le_succ _)))
      fun l hl v hv => by
        have h4 : (radL (SequenceAverages.hS T) l (4 * SequenceAverages.hS T + 1) : ℤ) ≤ (radW (SequenceAverages.hS T) j' : ℤ) := by
          exact_mod_cast radL_le_radW _ hl
        rw [ofs_ofs]
        refine (hboxb _ fun i => ?_).1
        have h1 := abs_add_le (w i) (v i)
        have h2 := hw i
        have h3 := hv i
        rw [Pi.add_apply]
        omega
  have hWx : SFBounds.Wf D'.toSeqDom U' (bc (D'.toSeqDom).toDomSeq (τ.map x)) (τ.map x) =
      SFBounds.Wf D.toSeqDom U b x :=
    Wf_agreeP D.toSeqDom D'.toSeqDom hL U U' hscy hkb hkb' hlat hlaty
      (fun ν => (congrArg (fun t => (τ.map x (τ.σ ν) - t).valMinAbs) (congrFun hbc (τ.σ ν))).trans
        (τ.valMinAbs_sub hx hbcX ν)) hAy hgb
  refine DeltaS_agreeP _ _ U U' _ _ f f' x (τ.map x)
    (τ.agreeP_of_box hx (fun w hw => hbox w fun i => (hw i).trans (by omega)) (by omega) (by omega))
    (fun w hw => ?_) hL hsc (fun w hw => ?_) (fun w hw => ?_) hWx
  · have hw' : ∀ i, |w i| ≤ (R : ℤ) := fun i => (hw i).trans (by omega)
    rw [← hmap w hw']
    exact hff w hw'
  · have hw' : ∀ i, |w i| ≤ (R : ℤ) - Blocks.half T.L j' := fun i => by
      have := hw i
      change |w i| ≤ (Blocks.half T.L j' : ℤ) at this
      omega
    exact Wf_agreeP D.toSeqDom D'.toSeqDom hL U U' hscy hkb hkb' hlat hlaty
      (fun ν => (vma_ofs_sub _ (w ∘ τ.σ.symm) (fun i => (hsmb w hw').2 _) (τ.σ ν)).trans
        ((congrArg w (τ.σ.symm_apply_apply ν)).trans (vma_ofs_sub _ w (hsmb w hw').1 ν).symm)) hAy hgb
  · have hw' : ∀ i, |w i| ≤ (R : ℤ) - Blocks.half T.L j' := fun i => by
      have := hw i
      change |w i| ≤ (Blocks.half T.L j' : ℤ) at this
      omega
    have hz := (hboxb w hw').1
    have hfb : f' (τ.map (ofs b w)) = f (ofs b w) := by
      have e : ofs b w = ofs x (o + w) := by rw [hbco, ofs_ofs]
      rw [e]
      exact hff (o + w) (hob2 w hw')
    exact (congrArg f' ((congrArg (fun a => ofs a (w ∘ τ.σ.symm)) hbc).trans
      (τ.map_ofs hbcX hz (hsmb w hw').1 (hsmb w hw').2).symm)).trans hfb

/-- `local_DeltaS_pt_gen` on the transport of a function supported in a set `Ω`. -/
theorem local_DeltaS_pt {N : ℕ} (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (D : LocalSpec T)
    (D' : LocalSpec T') (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
    (Ω : Set (Site (SequenceAverages.N0 T))) (v : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X)
    (hsc : (D'.toSeqDom).toDomSeq.sc (τ.map x) = (D.toSeqDom).toDomSeq.sc x)
    (hscn : (D.toSeqDom).toDomSeq.sc x ≤ T.mM + n + 1) (R : ℕ)
    (hscT : ∀ z, (D.toSeqDom).toDomSeq.sc z ≤ T.toDomSeq.sc z)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs x w ∈ X ∧ τ.CorrAt U U' (ofs x w))
    (hR : 2 * (Blocks.half T.L ((D.toSeqDom).toDomSeq.sc x) : ℤ) +
      (radW (SequenceAverages.hS T) ((D.toSeqDom).toDomSeq.sc x) : ℤ) + 1 ≤ (R : ℤ))
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ)) :
    DeltaS (D'.toSeqDom).toDomSeq U' (SFBounds.Wf D'.toSeqDom U') (τ.transportL Ω (piD Ω v)) (τ.map x) =
      DeltaS (D.toSeqDom).toDomSeq U (SFBounds.Wf D.toSeqDom U) (piD Ω v) x :=
  local_DeltaS_pt_gen τ hk hL D D' U U' (piD Ω v) (τ.transportL Ω (piD Ω v)) hx hsc hscn R hscT hbox
    (fun w hw => τ.transportL_piD Ω v (hbox w hw).1) hR hRN hRN'

/-- **The operators `Δ'_𝖺(𝐔)` of the two sequences themselves agree at `x` and `τ(x)`**, as in
`local_DeltaS_pt_gen`. -/
theorem seq_DeltaS_pt_gen {N : ℕ} (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L)
    (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
    (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)
    (f' : Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X)
    (hsc : T'.toDomSeq.sc (τ.map x) = T.toDomSeq.sc x)
    (hscn : T.toDomSeq.sc x ≤ T.mM + n + 1) (R : ℕ)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs x w ∈ X ∧ τ.CorrAt U U' (ofs x w))
    (hff : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → f' (τ.map (ofs x w)) = f (ofs x w))
    (hR : 2 * (Blocks.half T.L (T.toDomSeq.sc x) : ℤ) +
      (radW (SequenceAverages.hS T) (T.toDomSeq.sc x) : ℤ) + 1 ≤ (R : ℤ))
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ)) :
    DeltaS T'.toDomSeq U' (SFBounds.Wf T' U') f' (τ.map x) =
      DeltaS T.toDomSeq U (SFBounds.Wf T U) f x := by
  set j' := T.toDomSeq.sc x with hj'
  have hodd : 2 * Blocks.half T.L j' + 1 = T.L ^ j' := Blocks.two_half_add_one T.L_odd _
  have hR0 : (0 : ℤ) ≤ (radW (SequenceAverages.hS T) j' : ℤ) := by positivity
  have hhalf : 2 * (Blocks.half T.L j' : ℤ) < (SequenceAverages.N0 T : ℤ) := by omega
  -- the boxes around `x`
  have hsmall : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → (∀ i, 2 * |w i| < (SequenceAverages.N0 T : ℤ)) ∧
      ∀ i, 2 * |w i| < (SequenceAverages.N0 T' : ℤ) := fun w hw =>
    ⟨fun i => by have := hw i; have := abs_nonneg (w i); omega,
      fun i => by have := hw i; have := abs_nonneg (w i); omega⟩
  have hmap : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → τ.map (ofs x w) = ofs (τ.map x) (w ∘ τ.σ.symm) := fun w hw =>
    τ.map_ofs hx (hbox w hw).1 (hsmall w hw).1 (hsmall w hw).2
  -- the block centre of `x` and its image
  set b : Site (SequenceAverages.N0 T) := bc T.toDomSeq x with hb
  have hbcen : b = Blocks.cen T.L j' x := rfl
  set o : Fin 4 → ℤ := fun i => (b i - x i).valMinAbs with ho
  have hob : ∀ i, |o i| ≤ (Blocks.half T.L j' : ℤ) := fun i => by
    show |(b i - x i).valMinAbs| ≤ _
    rw [hbcen]
    exact abs_vma_cen_sub T.L j' hodd hhalf x i
  have hbco : b = ofs x o := ofs_vma x b
  have hoR : ∀ i, |o i| ≤ (R : ℤ) := fun i => by have := hob i; omega
  have hbcX : b ∈ X := by rw [hbco]; exact (hbox o hoR).1
  have hbc : bc T'.toDomSeq (τ.map x) = τ.map b := by
    show Blocks.cen T'.L (T'.toDomSeq.sc (τ.map x)) (τ.map x) = τ.map (Blocks.cen T.L j' x)
    rw [hsc, hL]
    refine (τ.map_cen (pow_dvd_pow _ hscn) ?_ ?_ hhalf hodd hx hbcX).symm
    · have h1 : j' ≤ T.k := T.toDomSeq.sc_le x
      rw [SequenceAverages.N0_eq]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
    · have h1 : j' ≤ T.k := T.toDomSeq.sc_le x
      rw [SequenceAverages.N0_eq, hL]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  -- the boxes around the block centre
  have hob2 : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ) - Blocks.half T.L j') → ∀ i, |(o + w) i| ≤ (R : ℤ) :=
    fun w hw i => by
      rw [Pi.add_apply]
      have := hob i
      have := hw i
      exact (abs_add_le _ _).trans (by omega)
  have hboxb : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ) - Blocks.half T.L j') →
      ofs b w ∈ X ∧ τ.CorrAt U U' (ofs b w) := fun w hw => by
    rw [hbco, ofs_ofs]
    exact hbox (o + w) (hob2 w hw)
  have hsmb : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ) - Blocks.half T.L j') →
      (∀ i, 2 * |w i| < (SequenceAverages.N0 T : ℤ)) ∧ ∀ i, 2 * |w i| < (SequenceAverages.N0 T' : ℤ) := fun w hw =>
    ⟨fun i => by have := hw i; have := abs_nonneg (w i); omega,
      fun i => by have := hw i; have := abs_nonneg (w i); omega⟩
  have hA : AgreeP τ.σ U U' b (τ.map b) (radW (SequenceAverages.hS T) j') :=
    τ.agreeP_of_box hbcX (fun w hw => hboxb w fun i => by have := hw i; omega) (by omega) (by omega)
  -- the scales of the block centres
  have hscb : T.toDomSeq.sc b = j' := sc_bc _ x
  have hlat : Blocks.InLat T.L (T.toDomSeq.sc b) b := inLat_bc (S := T.toDomSeq) x
  have hkb : T.toDomSeq.sc b ≤ T.k := T.toDomSeq.sc_le b
  have hkb' : T.toDomSeq.sc b ≤ T'.k := by rw [hk]; exact hkb
  have hA' : AgreeP τ.σ U U' b (τ.map b) (radW (SequenceAverages.hS T) (T.toDomSeq.sc b)) := by
    rw [hscb]; exact hA
  -- the block centre of `τ(x)`, its scale, and the configurations around it
  have hscy : T'.toDomSeq.sc (bc T'.toDomSeq (τ.map x)) = T.toDomSeq.sc b :=
    (sc_bc _ _).trans (hsc.trans hscb.symm)
  have hlaty := inLat_bc (S := T'.toDomSeq) (τ.map x)
  have hAy : AgreeP τ.σ U U' b (bc T'.toDomSeq (τ.map x))
      (radW (SequenceAverages.hS T) (T.toDomSeq.sc b)) := fun w hw μ =>
    (congrArg (U' (τ.σ μ)) (congrArg (fun a => ofs a (w ∘ τ.σ.symm)) hbc)).trans (hA' w hw μ)
  have hgb : τ.σ = 1 ∨ ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (Blocks.half T.L (T.toDomSeq.sc b) : ℤ)) →
      SGood T U (ofs b w) (T.toDomSeq.sc b) := by
    refine or_iff_not_imp_left.2 fun hσ w hw => ?_
    rw [hscb] at hw ⊢
    exact (((hboxb w fun i => (hw i).trans (by omega)).2.2).resolve_left hσ).sgood
      ((sc_ofs_bc T.toDomSeq x w hw).symm.le.trans (Nat.le_succ _))
      fun l hl v hv => by
        have h4 : (radL (SequenceAverages.hS T) l (4 * SequenceAverages.hS T + 1) : ℤ) ≤ (radW (SequenceAverages.hS T) j' : ℤ) := by
          exact_mod_cast radL_le_radW _ hl
        rw [ofs_ofs]
        refine (hboxb _ fun i => ?_).1
        have h1 := abs_add_le (w i) (v i)
        have h2 := hw i
        have h3 := hv i
        rw [Pi.add_apply]
        omega
  have hWx : SFBounds.Wf T' U' (bc T'.toDomSeq (τ.map x)) (τ.map x) =
      SFBounds.Wf T U b x :=
    Wf_agreeP T T' hL U U' hscy hkb hkb' hlat hlaty
      (fun ν => (congrArg (fun t => (τ.map x (τ.σ ν) - t).valMinAbs) (congrFun hbc (τ.σ ν))).trans
        (τ.valMinAbs_sub hx hbcX ν)) hAy hgb
  refine DeltaS_agreeP _ _ U U' _ _ f f' x (τ.map x)
    (τ.agreeP_of_box hx (fun w hw => hbox w fun i => (hw i).trans (by omega)) (by omega) (by omega))
    (fun w hw => ?_) hL hsc (fun w hw => ?_) (fun w hw => ?_) hWx
  · have hw' : ∀ i, |w i| ≤ (R : ℤ) := fun i => (hw i).trans (by omega)
    rw [← hmap w hw']
    exact hff w hw'
  · have hw' : ∀ i, |w i| ≤ (R : ℤ) - Blocks.half T.L j' := fun i => by
      have := hw i
      change |w i| ≤ (Blocks.half T.L j' : ℤ) at this
      omega
    exact Wf_agreeP T T' hL U U' hscy hkb hkb' hlat hlaty
      (fun ν => (vma_ofs_sub _ (w ∘ τ.σ.symm) (fun i => (hsmb w hw').2 _) (τ.σ ν)).trans
        ((congrArg w (τ.σ.symm_apply_apply ν)).trans (vma_ofs_sub _ w (hsmb w hw').1 ν).symm)) hAy hgb
  · have hw' : ∀ i, |w i| ≤ (R : ℤ) - Blocks.half T.L j' := fun i => by
      have := hw i
      change |w i| ≤ (Blocks.half T.L j' : ℤ) at this
      omega
    have hz := (hboxb w hw').1
    have hfb : f' (τ.map (ofs b w)) = f (ofs b w) := by
      have e : ofs b w = ofs x (o + w) := by rw [hbco, ofs_ofs]
      rw [e]
      exact hff (o + w) (hob2 w hw')
    exact (congrArg f' ((congrArg (fun a => ofs a (w ∘ τ.σ.symm)) hbc).trans
      (τ.map_ofs hbcX hz (hsmb w hw').1 (hsmb w hw').2).symm)).trans hfb

/-- `seq_DeltaS_pt_gen` on the transport of a function supported in a set `Ω`. -/
theorem seq_DeltaS_pt {N : ℕ} (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L)
    (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
    (Ω : Set (Site (SequenceAverages.N0 T))) (v : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X)
    (hsc : T'.toDomSeq.sc (τ.map x) = T.toDomSeq.sc x)
    (hscn : T.toDomSeq.sc x ≤ T.mM + n + 1) (R : ℕ)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs x w ∈ X ∧ τ.CorrAt U U' (ofs x w))
    (hR : 2 * (Blocks.half T.L (T.toDomSeq.sc x) : ℤ) +
      (radW (SequenceAverages.hS T) (T.toDomSeq.sc x) : ℤ) + 1 ≤ (R : ℤ))
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ)) :
    DeltaS T'.toDomSeq U' (SFBounds.Wf T' U') (τ.transportL Ω (piD Ω v)) (τ.map x) =
      DeltaS T.toDomSeq U (SFBounds.Wf T U) (piD Ω v) x :=
  seq_DeltaS_pt_gen τ hk hL U U' (piD Ω v) (τ.transportL Ω (piD Ω v)) hx hsc hscn R hbox
    (fun w hw => τ.transportL_piD Ω v (hbox w hw).1) hR hRN hRN'

end LocalOperator

section Small

/-- **The radii of the local sequence of a cube decrease from `ρ₀`.** -/
lemma cubeSpec_rhoI_le (e m' r : ℕ) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM) {j : ℕ} (hj : j ≤ T.k)
    (c : Tor (ellT T.L T.mT)) (i : ℕ) :
    rhoI (cubeSpec T e m' r hme heM j hj c) i ≤ (cubeSpec T e m' r hme heM j hj c).ρ 0 := by
  have hsp : ∀ l, 0 ≤ sp T.L T.k l := fun l => (sp_pos (k := T.k) T.Lpos l).le
  have hsM := sM_pos (S := T) j
  have hLe : (0 : ℝ) ≤ ((T.L ^ e : ℕ) : ℝ) := by positivity
  have hsum : ∀ i, ∑ l ∈ Finset.Ico i j, sp T.L T.k l ≤ ∑ l ∈ Finset.Ico 0 j, sp T.L T.k l := fun i =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le i)) (fun l _ _ => hsp l)
  have hs0 : 0 ≤ ∑ l ∈ Finset.Ico j j, sp T.L T.k l := by simp
  simp only [rhoI, cubeSpec]
  by_cases h : i ≤ j
  · simp only [h, ↓reduceIte]
    have := hsum i
    nlinarith
  · simp only [h, ↓reduceIte]
    have := hsum j
    have h0 : (0 : ℝ) ≤ ∑ l ∈ Finset.Ico j j, sp T.L T.k l := hs0
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have : 0 ≤ 2 * ((T.L ^ e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 j, sp T.L T.k l := by
      have := Finset.sum_nonneg (fun l (_ : l ∈ Finset.Ico 0 j) => hsp l)
      positivity
    nlinarith

/-- The sides of the grids grow with the index. -/
lemma sl_mono {m i i' : ℕ} (h : i ≤ i') :
    ((T.L ^ m : ℕ) : ℝ) * sp T.L T.k i ≤ ((T.L ^ m : ℕ) : ℝ) * sp T.L T.k i' := by
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold sp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL h) (eta_pos (k := T.k) T.Lpos).le

end Small

end GridMaps
end CoreLean
