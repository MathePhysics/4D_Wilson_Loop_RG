module

public import CoreLean.WilsonLoop.Proof.LatticeSymmetry
public import CoreLean.GridSupT
public import CoreLean.WilsonLoop.Core.Localisation
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # The scalar Green function `G'` of the local sequences under grid maps

`GridMap.cinv_map_F0`: the compressed inverse on the `0`-forms of a set `Ω ⊆ X` with values in `𝔤^c` (`piF0`) is carried
by the transport on `Ω` when the operators agree at the sites of `Ω` on the forms supported in `Ω` (as
`GridMap.cinv_map` for `piD`), in both invertibility cases (`cinv_transport_gen`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies LatticePaths SmallFieldDecay SmallFieldBlocks Blocks CompressedInverse WalkBridge
  PartitionUnity

variable {N : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **Compressed inverses under an intertwining map, in both invertibility cases**: if `J` intertwines the
projections and the compressed operators, is injective on the range of `Π` and onto the range of `Π'`, then it carries
the compressed inverses (both vanish when the kernels are not invertible). -/
theorem cinv_transport_gen {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] {P T : Module.End ℂ V} {P' T' : Module.End ℂ V'}
    (J : V →ₗ[ℂ] V') (hP : ∀ v, P (P v) = P v) (hP' : ∀ v, P' (P' v) = P' v) (hJP : ∀ v, J (P v) = P' (J v))
    (hJT : ∀ v, P' (T' (J (P v))) = J (P (T (P v))))
    (hsurj : ∀ w, P' w = w → ∃ u, P u = u ∧ J u = w) (hinj : ∀ u, P u = u → J u = 0 → u = 0) (g : V) :
    J (cinv P T g) = cinv P' T' (J g) := by
  by_cases hK : IsUnit (ckern P T)
  · exact cinv_intertwine J hP hP' hK (ckern_isUnit_transfer J hP hP' hK hJT hsurj hinj) hJP hJT g
  · have hK' : ¬ IsUnit (ckern P' T') := fun h => hK (ckern_isUnit_transfer_rev J hP h hJP hJT hinj)
    rw [cinv_of_not_isUnit hK, cinv_of_not_isUnit hK', LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- **A grid map carries the compressed inverses on the `𝔤^c`-valued `0`-forms of a set.** -/
theorem GridMap.cinv_map_F0 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (τ : GridMap T T' n X)
    {Ω : Set (Site (SequenceAverages.N0 T))} {Ω' : Set (Site (SequenceAverages.N0 T'))} (hΩX : Ω ⊆ X)
    (hΩmap : ∀ x ∈ Ω, τ.map x ∈ Ω') (hΩ' : ∀ y ∈ Ω', ∃ x ∈ Ω, τ.map x = y)
    {Top : Module.End ℂ (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)}
    {Top' : Module.End ℂ (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)}
    (hpt : ∀ x ∈ Ω, ∀ v, Top' (τ.transportL Ω (SequenceOperators.piF0 hG Ω v)) (τ.map x) =
      Top (SequenceOperators.piF0 hG Ω v) x)
    (g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    τ.transportL Ω (cinv (SequenceOperators.piF0 hG Ω) Top g) =
      cinv (SequenceOperators.piF0 hG Ω') Top' (τ.transportL Ω g) := by
  classical
  have hoff : ∀ (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) (y : Site (SequenceAverages.N0 T')),
      y ∉ Ω' → τ.transportL Ω f y = 0 := fun f y hy =>
    τ.transportL_nmem f fun ⟨x, ⟨hxΩ, _⟩, hxy⟩ => hy (hxy ▸ hΩmap x hxΩ)
  have hF0 : ∀ {m : ℕ} [NeZero m] (Ω₀ : Set (Site m)) (f : Site m → Matrix (Fin N) (Fin N) ℂ) (y : Site m),
      SequenceOperators.piF0 hG Ω₀ f y = if y ∈ Ω₀ then piProj hG (f y) else 0 := fun Ω₀ f y => by
    show Ω₀.indicator (fun x => piProj hG (f x)) y = _
    rw [Set.indicator_apply]
  refine cinv_transport_gen (τ.transportL Ω) (SequenceOperators.piF0_idem hG Ω) (SequenceOperators.piF0_idem hG Ω')
    (fun v => ?_) (fun v => ?_) (fun w hw => ?_) (fun u hu h0 => ?_) g
  · funext y
    rw [hF0]
    split_ifs with hy
    · obtain ⟨x, hx, rfl⟩ := hΩ' y hy
      rw [τ.transportL_map_mem _ (hΩX hx) hx, τ.transportL_map_mem _ (hΩX hx) hx, hF0,
        ite_eq_left_of_eq_true _ _ (eq_true hx)]
    · exact hoff _ y hy
  · funext y
    rw [hF0]
    split_ifs with hy
    · obtain ⟨x, hx, rfl⟩ := hΩ' y hy
      rw [hpt x hx v, τ.transportL_map_mem _ (hΩX hx) hx, hF0, ite_eq_left_of_eq_true _ _ (eq_true hx)]
    · exact (hoff _ y hy).symm
  · refine ⟨SequenceOperators.piF0 hG Ω (fun x => w (τ.map x)), SequenceOperators.piF0_idem hG Ω _, ?_⟩
    funext y
    by_cases hy : y ∈ Ω'
    · obtain ⟨x, hx, rfl⟩ := hΩ' y hy
      rw [τ.transportL_map_mem _ (hΩX hx) hx, hF0, ite_eq_left_of_eq_true _ _ (eq_true hx)]
      conv_rhs => rw [← hw]
      rw [hF0, ite_eq_left_of_eq_true _ _ (eq_true (hΩmap x hx))]
    · rw [hoff _ y hy, ← hw, hF0, ite_eq_right_of_eq_false _ _ (eq_false hy)]
  · funext x
    by_cases hx : x ∈ Ω
    · rw [← τ.transportL_map_mem u (hΩX hx) hx, h0]
      rfl
    · rw [← hu, hF0, ite_eq_right_of_eq_false _ _ (eq_false hx)]
      rfl

/-- The transport on `Ω` of a `0`-form projected to `Ω` takes at `τ(z)`, `z ∈ X`, the value at `z`. -/
lemma GridMap.transportL_piF0 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (τ : GridMap T T' n X)
    (Ω : Set (Site (SequenceAverages.N0 T))) (v : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)
    {z : Site (SequenceAverages.N0 T)} (hz : z ∈ X) :
    τ.transportL Ω (SequenceOperators.piF0 hG Ω v) (τ.map z) = SequenceOperators.piF0 hG Ω v z := by
  classical
  by_cases hzΩ : z ∈ Ω
  · exact τ.transportL_map_mem _ hz hzΩ
  · rw [τ.transportL_map_nmem _ hz hzΩ]
    show 0 = Ω.indicator (fun x => piProj hG (v x)) z
    rw [Set.indicator_of_notMem hzΩ]

/-- **The scalar Green function `G'` of the local sequence of a cube under a grid map** (`Gcube_map` with the
projection to `𝔤^c` and `Δ'_𝖺 = a₀^{-2}Δ'_𝖺(𝐔)`). -/
theorem Gp_cube_map {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    {e m' r : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM) (heM' : e + 1 ≤ T'.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hqn : (q.1 : ℕ) ≤ n) (hjk : (q.1 : ℕ) + 1 ≤ T.k)
    (hj : (q.1 : ℕ) ≤ T.k) (hj' : (q.1 : ℕ) ≤ T'.k)
    (href : refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ∈ X) (hci : ciSite q ∈ X)
    {D : Set (Site (SequenceAverages.N0 T))} {D' : Set (Site (SequenceAverages.N0 T'))}
    (hDc : ∀ x ∈ X, τ.map x ∈ D' ↔ x ∈ D)
    (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
    (hdom : ∀ x ∈ ballC q ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0),
      ∀ i, (q.1 : ℕ) ≤ i → i ≤ (q.1 : ℕ) + 1 → (T'.ef (τ.map x) ∈ T'.Ω i ↔ T.ef x ∈ T.Ω i))
    (hsmall : (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 +
      ((T.L ^ m' : ℕ) : ℝ) * sp T.L T.k ((q.1 : ℕ) + 1) / 2 ≤ ellT T.L T.mT / 2)
    (hsmall' : (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 +
      ((T.L ^ m' : ℕ) : ℝ) * sp T.L T.k ((q.1 : ℕ) + 1) / 2 ≤ ellT T'.L T'.mT / 2)
    (Rd R : ℕ) (hRd : (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 + eta T.L T.k ≤
      Rd * eta T.L T.k)
    (hRR : ∀ j', j' ≤ (q.1 : ℕ) + 1 →
      2 * (Blocks.half T.L j' : ℤ) + (radW (SequenceAverages.hS T) j' : ℤ) + 1 ≤ (R : ℤ))
    (hscT : ∀ z, ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom).toDomSeq.sc z ≤ T.toDomSeq.sc z)
    (hbig : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (Rd : ℤ) + R) →
      ofs (ciSite q) w ∈ X ∧ τ.CorrAt U U' (ofs (ciSite q) w))
    (hN : 4 * ((Rd : ℤ) + R) < (SequenceAverages.N0 T : ℤ))
    (hN' : 4 * ((Rd : ℤ) + R) < (SequenceAverages.N0 T' : ℤ))
    (g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    τ.transportL (D ∩ ballC q ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0))
      (cinv (SequenceOperators.piF0 hG (D ∩ ballC q ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0)))
        (SequenceOperators.DeltaP (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1) g) =
      cinv (SequenceOperators.piF0 hG (D' ∩ ballC (hM := hM') (hR := hR') (τ.cubeMap hk q)
          ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0)))
        (SequenceOperators.DeltaP (cubeSpec T' e m' r hme heM' q.1 hj' (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1)
        (τ.transportL (D ∩ ballC q ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0)) g) := by
  have hRdR : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (Rd : ℤ)) → ∀ i, |w i| ≤ (Rd : ℤ) + R := fun w hw i => by
    have := hw i; omega
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := τ.clip_map (τ.ballC_map hk hL hmM q (by omega) href hci Rd hRd
    (fun w hw => (hbig w (hRdR w hw)).1) (by omega)) hDc
  refine τ.cinv_map_F0 hG hΩX hΩmap hΩ' (fun x hx v => ?_) g
  -- the agreement of the operators at a site of the ball
  have hxX := hΩX hx
  replace hx := hx.2
  have hsc := cubeSpec_sc_map (hM' := hM') (hR' := hR') τ hk hL hmM hme heM heM' q hqn hjk hj hj' href hci hxX
    (hdom x hx) (fun i hi => cubeSpec_small_rho hme heM hj _ hsmall i hi)
    (fun i hi => cubeSpec_small_rho hme heM hj _ hsmall' i hi)
    (fun i hi μ => cubeSpec_small_off hme heM q hj hsmall hx i hi μ)
    (fun i hi μ => cubeSpec_small_off hme heM q hj hsmall' hx i hi μ)
  have hsc1 := localSc_le (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))) x
  have hscj : ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom).toDomSeq.sc x ≤
      (q.1 : ℕ) + 1 := hsc1
  have hox : ∀ μ, |(x μ - ciSite q μ).valMinAbs| ≤ (Rd : ℤ) := fun μ => abs_vma_le_of_dist q hx hRd μ
  have hR0 : (0 : ℤ) ≤ (R : ℤ) := by positivity
  have ha : ((SequenceAverages.a0 (cubeSpec T' e m' r hme heM' q.1 hj' (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom : ℝ) : ℂ) =
      ((SequenceAverages.a0 (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom : ℝ) : ℂ) := by
    show ((SequenceAverages.a0 T' : ℝ) : ℂ) = ((SequenceAverages.a0 T : ℝ) : ℂ)
    have he : eta T'.L T'.k = eta T.L T.k := by rw [hL, hk]
    unfold SequenceAverages.a0
    rw [he]
  refine (congrFun (LinearMap.congr_fun (SFBounds.DeltaP_eq (cubeSpec T' e m' r hme heM' q.1 hj' (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom U') _) _).trans
    (Eq.trans ?_ (congrFun (LinearMap.congr_fun (SFBounds.DeltaP_eq (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom U) _) _).symm)
  show (_ : ℂ) • (_ : Matrix (Fin N) (Fin N) ℂ) = (_ : ℂ) • (_ : Matrix (Fin N) (Fin N) ℂ)
  rw [ha]
  congr 1
  have hboxx : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs x w ∈ X ∧
      τ.CorrAt U U' (ofs x w) := fun w hw => by
    have e : ofs x w = ofs (ciSite q) ((fun μ => (x μ - ciSite q μ).valMinAbs) + w) := by
      conv_lhs => rw [ofs_vma (ciSite q) x]
      rw [ofs_ofs]
    rw [e]
    refine hbig _ fun i => ?_
    rw [Pi.add_apply]
    have := hox i
    have := hw i
    exact (abs_add_le _ _).trans (by omega)
  exact local_DeltaS_pt_gen τ hk hL _ _ U U' _ _ hxX hsc (by omega) R hscT hboxx
    (fun w hw => τ.transportL_piF0 hG _ v (hboxx w hw).1) (hRR _ hscj) (by omega) (by omega)


end GridMaps
end CoreLean
