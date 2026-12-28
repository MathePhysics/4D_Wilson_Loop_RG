module

public import CoreLean.GridVecGreen

@[expose] public section

/-! # The units `𝒰_□` and `𝒱_□` under grid maps (`lem:local-units`(iii))

`f_𝔰 = D^*_𝐔K' + D_𝐔ψ' + p'` agrees at matching sites near a cube with `CubeOK` (`WGrid.fSource_pt`); with the
transport of `G_□` on the ball (`WGrid.vectorCubeGreen_transport`) and that of the multiplications by `h_□`, the unit
`𝒰_□ = h_□G_□h_□f_𝔰` satisfies `eq:walk-locality` (`WGrid.famTransport_luU`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex

variable {N : ℕ}

/-- `D^*_𝐔` of a `2`-form at a site. -/
lemma Ds2Lin_apply {S : SeqDom} (a : ℂ) (U : Config N (SequenceAverages.N0 S))
    (K : Form2 N (SequenceAverages.N0 S)) (μ : Fin 4) :
    Ds2Lin a U K μ = ∑ ν, if ν ≠ μ then Ds1 a U (Pi.single ν (K ν μ)) else 0 := by
  simp only [Ds2Lin, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : ν ≠ μ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
    rfl

/-- **The values of a compressed inverse on `1`-forms vanish outside the set.** -/
lemma cinv_piF1_supp {m : ℕ} [NeZero m] [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (Ω : Set (Site m))
    (Top : Module.End ℂ (Form1 N m)) (g : Form1 N m) (μ : Fin 4) {z : Site m} (hz : z ∉ Ω) :
    cinv (SequenceOperators.piF1 hG Ω) Top g μ z = 0 := by
  have h := congrFun (congrFun (P_cinv (T := Top) (SequenceOperators.piF1_idem hG Ω) g) μ) z
  rw [← h, piF1_apply, ite_eq_right_of_eq_false _ _
    (eq_false fun (h : z ∈ Ω ∧ z + unit m μ ∈ Ω) => hz h.1)]

namespace WGrid

variable (G : WGrid)

/-- **`h_□` on `1`-forms under the transport on `X`.** -/
lemma HL_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (u : Form1 N (SequenceAverages.N0 G.T)) :
    HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) (G.τ.transportF1 G.X u) =
      G.τ.transportF1 G.X (HL (hWDir _ G.hM G.hR G.hD q) u) := by
  obtain ⟨hs, hs'⟩ := G.hsuppX hq
  funext ν'
  exact mul_transport G.τ _ _ (fun z hz => ⟨hs z hz, hs z hz, hs z hz⟩) hs'
    (fun z hz h1 => G.hmapH hq z hz h1) (u _)

/-- **`f_𝔰` at matching sites**: at a site whose box of the radius `2` lies in `X` with the configurations related,
`f_𝔰` of the transported source at `τ(z)` is `f_𝔰` at `z`. -/
lemma fSource_pt [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (s : Form2 N (SequenceAverages.N0 G.T) × ((Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) ×
      Form1 N (SequenceAverages.N0 G.T)))
    {z : Site (SequenceAverages.N0 G.T)} (hzX : z ∈ G.X)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((2 : ℕ) : ℤ)) → ofs z w ∈ G.X ∧
      G.τ.CorrAt U U' (ofs z w)) (μ : Fin 4) :
    fSource U' (G.τ.transportSrc G.X s) (G.τ.σ μ) (G.τ.map z) = fSource U s μ z := by
  have hN := G.hsm40
  have hN' := G.hsm40'
  have hL1 := Nat.one_le_pow (G.mw + G.n) G.S.L G.S.Lpos
  have hN5 : 2 * ((2 : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have : 40 ≤ SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) := by omega
    show 2 * ((2 : ℕ) : ℤ) < ((SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℕ) : ℤ)
    omega
  have hN5' : 2 * ((2 : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have : 40 ≤ SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') := by omega
    show 2 * ((2 : ℕ) : ℤ) < ((SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℕ) : ℤ)
    omega
  have hA := G.τ.agreeP_of_box hzX hbox hN5 hN5'
  have hJ : ∀ (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) (w : Fin 4 → ℤ),
      (∀ i, |w i| ≤ ((2 : ℕ) : ℤ)) → G.τ.transportL G.X f (ofs (G.τ.map z) (w ∘ G.τ.σ.symm)) = f (ofs z w) := fun f w hw => by
    rw [← G.τ.map_ofs hzX (hbox w hw).1 (fun i => by have := hw i; omega) (fun i => by have := hw i; omega)]
    exact G.τ.transportL_map_mem f (hbox w hw).1 (hbox w hw).1
  have ha : PairConcrete.aC G.T' = PairConcrete.aC G.T := G.a0_eq
  show Ds2Lin (PairConcrete.aC G.T') U' (G.τ.transportSrc G.X s).1 (G.τ.σ μ) (G.τ.map z) +
      D0 (PairConcrete.aC G.T') U' (G.τ.transportSrc G.X s).2.1 (G.τ.σ μ) (G.τ.map z) +
      (G.τ.transportSrc G.X s).2.2 (G.τ.σ μ) (G.τ.map z) =
    Ds2Lin (PairConcrete.aC G.T) U s.1 μ z + D0 (PairConcrete.aC G.T) U s.2.1 μ z + s.2.2 μ z
  rw [ha]
  have e3 : (G.τ.transportSrc G.X s).2.2 (G.τ.σ μ) (G.τ.map z) = s.2.2 μ z :=
    (G.τ.transportL_map_mem _ hzX hzX).trans (congrArg (fun ν => s.2.2 ν z) (G.τ.σ.symm_apply_apply μ))
  have e2 : D0 (PairConcrete.aC G.T) U' (G.τ.transportSrc G.X s).2.1 (G.τ.σ μ) (G.τ.map z) =
      D0 (PairConcrete.aC G.T) U s.2.1 μ z := by
    have hw : ∀ i, |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| ≤ ((2 : ℕ) : ℤ) := fun i =>
      (abs_single_le_one μ i (c := 1) (by simp)).trans (by norm_num)
    unfold D0 Dfw
    rw [hA.zero μ, add_unit_eq_ofs, add_unit_eq_ofs]
    show _ • (Ad _ (G.τ.transportL G.X s.2.1 (ofs (G.τ.map z) (Pi.single (G.τ.σ μ) 1))) -
      G.τ.transportL G.X s.2.1 (G.τ.map z)) = _
    rw [← single_comp_symm, hJ s.2.1 _ hw, G.τ.transportL_map_mem _ hzX hzX]
  have e1 : Ds2Lin (PairConcrete.aC G.T) U' (G.τ.transportSrc G.X s).1 (G.τ.σ μ) (G.τ.map z) =
      Ds2Lin (PairConcrete.aC G.T) U s.1 μ z := by
    rw [Ds2Lin_apply, Ds2Lin_apply, Finset.sum_apply, Finset.sum_apply]
    refine (Equiv.sum_comp G.τ.σ _).symm.trans (Finset.sum_congr rfl fun ν _ => ?_)
    by_cases h : ν ≠ μ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (G.τ.σ.injective.ne h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
      refine Ds1_agreeP _ hA fun w hw ρ => ?_
      have hw2 : ∀ i, |w i| ≤ ((2 : ℕ) : ℤ) := fun i => (hw i).trans (by norm_num)
      by_cases hρ : ρ = ν
      · subst hρ
        rw [Pi.single_eq_same, Pi.single_eq_same]
        refine (hJ _ w hw2).trans ?_
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      · rw [Pi.single_eq_of_ne (G.τ.σ.injective.ne hρ), Pi.single_eq_of_ne hρ]
        rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h fun h2 => h' (congrArg G.τ.σ h2)), ite_eq_right_of_eq_false _ _ (eq_false h)]
      rfl
  rw [e1, e2, e3]

end WGrid

namespace WGrid

variable (G : WGrid)

/-- The values of `G_□` of a cube with `CubeOK` vanish outside its ball. -/
lemma vectorCubeGreen_supp [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Form1 N (SequenceAverages.N0 G.T)) (μ : Fin 4) {z : Site (SequenceAverages.N0 G.T)}
    (hz : z ∉ G.cb q ((G.DL q (G.hjT hq)).ρ 0)) :
    vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q g μ z = 0 := by
  obtain ⟨h1, -, -, -⟩ := G.dir_op_eq hq
  unfold vectorCubeGreen
  rw [h1]
  exact cinv_piF1_supp hG _ _ g μ hz

/-- **`G_□` under the transport on `X`**, on any form: `G_□` reads its argument at the bonds of its Dirichlet set and
has its values there. -/
lemma vectorCubeGreen_X [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (w : Form1 N (SequenceAverages.N0 G.T)) :
    vectorCubeGreen G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportF1 G.X w) =
      G.τ.transportF1 G.X (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q w) := by
  classical
  obtain ⟨-, -, h3, -⟩ := G.dir_op_eq hq
  obtain ⟨hΩX, -, hΩ'⟩ := G.cb_map hq (G.hjT hq)
  have hP : SequenceOperators.piF1 hG (G.cb' (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)) (G.τ.transportF1 G.X w) =
      SequenceOperators.piF1 hG (G.cb' (G.cm q) ((G.DL q (G.hjT hq)).ρ 0))
        (G.τ.transportF1L (G.cb q ((G.DL q (G.hjT hq)).ρ 0)) w) := by
    funext ν' y
    obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
    rw [piF1_apply, piF1_apply]
    split_ifs with hy
    · obtain ⟨x, hx, rfl⟩ := hΩ' y hy.1
      rw [GridMap.transportF1_apply, GridMap.transportF1L_apply, G.τ.transportL_map_mem _ (hΩX hx) (hΩX hx),
        G.τ.transportL_map_mem _ (hΩX hx) hx]
    · rfl
  have e1 : vectorCubeGreen G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportF1 G.X w) =
      vectorCubeGreen G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
        (G.τ.transportF1L (G.cb q ((G.DL q (G.hjT hq)).ρ 0)) w) := by
    unfold vectorCubeGreen
    rw [h3, ← cinv_P (SequenceOperators.piF1_idem hG _) (G.τ.transportF1 G.X w), hP,
      cinv_P (SequenceOperators.piF1_idem hG _)]
  rw [e1, ← G.vectorCubeGreen_transport hG hq hρd w]
  funext ν
  exact G.τ.transportL_eq_X _ fun z hz => G.vectorCubeGreen_supp hG hq w _ hz

/-- **`eq:walk-locality` for `𝒰_□ = h_□G_□h_□f_𝔰`** (`lem:local-units`(iii)), for `R_d + 2P ≤ ρ_B`. -/
theorem famTransport_luU [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (G.τ.transportSrc G.X) (G.τ.transportF1 (N := N) G.X) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω1 RW)
      (fun q Φ => LinearMap.toContinuousLinearMap (unitU (hD := G.hD) G.hme G.heM hG q.1 Φ.U))
      (G.ω1' RW)
      (fun q Φ => LinearMap.toContinuousLinearMap (unitU (hD := G.hD') G.hme G.heM' hG q.1 Φ.U)) :=
  G.famTransport_one _ _ 𝔔 RW _ _ fun q q' hq' Φ Φ' hok s => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [LinearMap.coe_toContinuousLinearMap']
    obtain ⟨hs, hs'⟩ := G.hsuppX hok
    have hP12 := G.P_ge_12 q.1.1
    have h3 := G.hρB3 _ hok.2.2.1
    -- the inner factor `h_□f_𝔰`
    have hin : HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q.1)) (fSource Φ'.U (G.τ.transportSrc G.X s)) =
        G.τ.transportF1 G.X (HL (hWDir _ G.hM G.hR G.hD q.1) (fSource Φ.U s)) := by
      funext ν'
      obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
      rw [GridMap.transportF1_apply]
      refine mul_transport' G.τ _ _ (fun z hz => ⟨hs z hz, hs z hz⟩) hs' (fun z hz h1 => G.hmapH hok z hz h1)
        (fSource Φ.U s ν) (fSource Φ'.U (G.τ.transportSrc G.X s) (G.τ.σ ν)) fun z hzX hz => ?_
      have hzc := G.enl0_near hok (hWDir_ne_enl G.hD q.1 hz)
      exact G.fSource_pt s hzX (G.box_gen hok hzc (r := ((2 : ℕ) : ℤ)) (by omega)) ν
    set w := HL (hWDir _ G.hM G.hR G.hD q.1) (fSource Φ.U s) with hwdef
    show HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q.1))
        (vectorCubeGreen G.hM' G.hR' G.hme G.heM' G.hD' hG Φ'.U (G.cm q.1)
          (HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q.1)) (fSource Φ'.U (G.τ.transportSrc G.X s)))) =
      G.τ.transportF1 G.X (HL (hWDir _ G.hM G.hR G.hD q.1)
        (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG Φ.U q.1 w))
    rw [hin, G.vectorCubeGreen_X hG hok (hρd _ hok.2.2.1) w, G.HL_transport hok]

end WGrid

end GridMaps
end CoreLean
