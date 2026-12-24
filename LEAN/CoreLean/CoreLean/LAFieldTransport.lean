module

public import CoreLean.ParamLocM
public import CoreLean.LASrcTransport
public import CoreLean.LAQuadOpTransport

@[expose] public section

/-! # The function of the triple with parameters under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "the function of the fluctuation with parameters
is the function of the triple which they form", and it is carried. The abstract statement (`tripleSolCan_transport`)
asks for the transports of the operators, the remainder, the compressed `Δ^{(2)}`, the gradients and the norms; for a
grid map they are `paramTripleOps_transport`, `remainder_transport`, `quadOp_transport`, the norms of
`LANormTransport`, and the gradients: at a supported form `X` with `u[X] ≤ 2a₅` the canonical linearising steps of the
two settings are analytic (`dcan_analyticAt`), and the potentials agree along the lines `X + tδ_{μ,z}W` near `t = 0`
(`potential_transport`, the linearising steps being carried where `u ≤ a₃`, `tripleDcan_transport`, which holds near
`t = 0` by the continuity of `u`), so the gradients are carried (`grad_transport_of_var`): `grad_transport`.
* `grad_transport`, `tripleSol_transport`. -/

open scoped Classical Matrix.Norms.L2Operator Matrix
open Filter Topology

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths ConcretePairing PairConcrete

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}
  {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))}
  {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {q₀ : E} {q₀' : E'} {V : E → Config N (SequenceAverages.N0 G.T)} {V' : E' → Config N (SequenceAverages.N0 G.T')}
  {s : E → Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) × Form1 N (SequenceAverages.N0 G.T)}
  {s' : E' → Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
    Form1 N (SequenceAverages.N0 G.T')}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}

/-- The transport of the rows is linear, hence holomorphic. -/
lemma zRowMap_analyticAt (ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ) :
    AnalyticAt ℂ (zRowMap (G := G) (Z := Z) (Z' := Z') (N := N)) ν := by
  rw [analyticAt_pi_iff]
  intro c'
  by_cases h : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'.val
  · obtain ⟨c, hc, hcc⟩ := h
    have e : (fun ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ => zRowMap (Z' := Z') ν c') =
        fun ν => if hZ : c ∈ retainedTripleSetRows (S := G.T) Z then ν ⟨c, hZ⟩ else 0 := by
      funext ν
      show G.transportD (extRows Z ν) c'.val = _
      rw [← hcc, G.transportD_map]
      rfl
    rw [e]
    split_ifs with hZ
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : retainedTripleSetRows (S := G.T) Z =>
        Matrix (Fin N) (Fin N) ℂ) ⟨c, hZ⟩).analyticAt ν
    · exact analyticAt_const
  · have e : (fun ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ => zRowMap (Z' := Z') ν c') =
        fun _ => 0 := by
      funext ν
      exact G.transportD_nmem _ h
    rw [e]
    exact analyticAt_const

/-- **The gradients with the canonical linearising steps are carried** (see the module documentation). -/
theorem grad_transport (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    {op : E → RetainedTripleSetOperators (S := G.T) hG Z} {op' : E' → RetainedTripleSetOperators (S := G.T') hG Z'}
    {D : E × retainedTripleFineSpace (S := G.T) hG Z → (retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ)}
    {D' : E' × retainedTripleFineSpace (S := G.T') hG Z' →
      (retainedTripleSetRows (S := G.T') Z' → Matrix (Fin N) (Fin N) ℂ)}
    (hFP : RetainedTripleSetFixedPointsAtD (S := G.T) hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD (S := G.T') hG Z' q₀' V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' B)
    (hbox : BoxAgree4 G Z (V q₀) (V' q₀'))
    (hrow : ∀ c : retainedTripleSetRows (S := G.T) Z, ∃ q, G.CubeOK (V q₀) (V' q₀') q ∧ G.NearB q c.val)
    (hJ : ∀ x ∈ G.T.ef ⁻¹' Z, ∀ μ, retainedTripleSource (S := G.T') (V' q₀') (s' q₀') (G.τ.σ μ) (G.τ.map x) =
      retainedTripleSource (S := G.T) (V q₀) (s q₀) μ x)
    (hH : ∀ ν, (op' q₀').H (zRowMap (Z' := Z') ν) = spaceMap hG hZX hZZ ((op q₀).H ν))
    (X : retainedTripleFineSpace (S := G.T) hG Z) (hX : landauValueNorm (S := G.T) (fun _ => 1) (-1) X.val ≤ 2 * a₅) :
    retainedTripleSetGradient (S := G.T') hG Z' (V' q₀') (retainedTripleSource (S := G.T') (V' q₀') (s' q₀')) (op' q₀')
        (fun Y => tripleDcan (S := G.T') hG Z' (V' q₀') (op' q₀') (retainedLinearisingRadius G.T'.L c₄ κ κ' B)
          (retainedTripleCompress (S := G.T') hG Z' Y)) (spaceMap hG hZX hZZ X) =
      spaceMap hG hZX hZZ (retainedTripleSetGradient (S := G.T) hG Z (V q₀)
        (retainedTripleSource (S := G.T) (V q₀) (s q₀)) (op q₀)
        (fun Y => tripleDcan (S := G.T) hG Z (V q₀) (op q₀) (retainedLinearisingRadius G.T.L c₄ κ κ' B)
          (retainedTripleCompress (S := G.T) hG Z Y)) X) := by
  set a₃ := retainedLinearisingRadius G.T.L c₄ κ κ' B with ha₃
  have hLL : G.T'.L = G.T.L := G.hL
  have ha3' : retainedLinearisingRadius G.T'.L c₄ κ κ' B = a₃ := by rw [hLL]
  have hXa : landauValueNorm (S := G.T) (fun _ => 1) (-1) X.val < a₃ := by linarith only [hX, h4, ha₅]
  -- the canonical linearising steps are carried where `u ≤ a₃`
  have hDt : ∀ Y : retainedTripleFineSpace (S := G.T) hG Z, landauValueNorm (S := G.T) (fun _ => 1) (-1) Y.val ≤ a₃ →
      tripleDcan (S := G.T') hG Z' (V' q₀') (op' q₀') (retainedLinearisingRadius G.T'.L c₄ κ κ' B)
          (retainedTripleCompress (S := G.T') hG Z' (spaceMap hG hZX hZZ Y).val) =
        zRowMap (Z' := Z') (tripleDcan (S := G.T) hG Z (V q₀) (op q₀) a₃ (retainedTripleCompress (S := G.T) hG Z Y.val)) :=
    fun Y hY => by
      rw [retainedTripleCompress_self, retainedTripleCompress_self]
      exact tripleDcan_transport hFP hFP' hLL (spaceMap hG hZX hZZ) zRowMap hH
        (eventually_remainder_transport hG hZX hZZ hrow) zRowMap_analyticAt (zRowMap_lieC hZX hZZ) (layerNorm_zRowMap_le hZX hZZ)
        (u_spaceMap_le hG hZX hZZ) Y hY
  -- the potentials agree at the supported forms with `u ≤ a₃`
  have hpot : ∀ Y : retainedTripleFineSpace (S := G.T) hG Z, landauValueNorm (S := G.T) (fun _ => 1) (-1) Y.val ≤ a₃ →
      retainedTripleSetPotential (S := G.T') hG Z' (V' q₀') (retainedTripleSource (S := G.T') (V' q₀') (s' q₀'))
          (op' q₀') (fun Y => tripleDcan (S := G.T') hG Z' (V' q₀') (op' q₀')
            (retainedLinearisingRadius G.T'.L c₄ κ κ' B) (retainedTripleCompress (S := G.T') hG Z' Y))
          (spaceMap hG hZX hZZ Y).val =
        retainedTripleSetPotential (S := G.T) hG Z (V q₀) (retainedTripleSource (S := G.T) (V q₀) (s q₀)) (op q₀)
          (fun Y => tripleDcan (S := G.T) hG Z (V q₀) (op q₀) a₃ (retainedTripleCompress (S := G.T) hG Z Y)) Y.val :=
    fun Y hY => potential_transport hG hZX hZZ hbox hrow hJ hH Y (hDt Y hY)
  refine grad_transport_of_var hG hZX hZZ _ _ _ _ _ _ _ _ X ?_ ?_ ?_
  · refine dcan_analyticAt hFP ?_
    rw [retainedTripleCompress_self]; exact hXa
  · refine dcan_analyticAt hFP' ?_
    rw [retainedTripleCompress_self, ha3']
    exact lt_of_le_of_lt (u_spaceMap_le hG hZX hZZ X) hXa
  · intro μ z W hz hW
    have hs := WalkFamilies.single1_mem_space (S := G.T) hG Z hz hW
    set e : retainedTripleFineSpace (S := G.T) hG Z := ⟨single1 μ z W, hs⟩ with he
    have hcont : Continuous fun t : ℂ => landauValueNorm (S := G.T) (fun _ => 1) (-1) (X.val + t • single1 μ z W) :=
      (WalkLocal.continuous_landauValueNorm (S := G.T) _ _).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hev : ∀ᶠ t in 𝓝 (0 : ℂ), landauValueNorm (S := G.T) (fun _ => 1) (-1) (X.val + t • single1 μ z W) < a₃ := by
      have h0 : landauValueNorm (S := G.T) (fun _ => 1) (-1) (X.val + (0 : ℂ) • single1 μ z W) < a₃ := by
        rw [zero_smul, add_zero]; exact hXa
      exact (hcont.tendsto 0).eventually (gt_mem_nhds h0)
    filter_upwards [hev] with t ht
    have hY : (X + t • e).val = X.val + t • single1 μ z W := rfl
    have hY' : (spaceMap hG hZX hZZ (X + t • e)).val = (spaceMap hG hZX hZZ X).val + t • single1 (G.τ.σ μ) (G.τ.map z) W := by
      rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, spaceMap_single hG hZX hZZ hz.1 hs]
    rw [← hY, ← hY', hpot (X + t • e) (by rw [hY]; exact ht.le), hpot X hXa.le]

/-- **The reconstructed solution of the triple is carried** by the grid map, for configurations and currents which
agree near `𝐞⁻¹Z`, rows near cubes with `CubeOK`, and carried operators. -/
theorem tripleSol_transport (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    {op : E → RetainedTripleSetOperators (S := G.T) hG Z} {op' : E' → RetainedTripleSetOperators (S := G.T') hG Z'}
    {D : E × retainedTripleFineSpace (S := G.T) hG Z → (retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ)}
    {D' : E' × retainedTripleFineSpace (S := G.T') hG Z' →
      (retainedTripleSetRows (S := G.T') Z' → Matrix (Fin N) (Fin N) ℂ)}
    (hFP : RetainedTripleSetFixedPointsAtD (S := G.T) hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD (S := G.T') hG Z' q₀' V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' B)
    (hbox : BoxAgree4 G Z (V q₀) (V' q₀'))
    (hrow : ∀ c : retainedTripleSetRows (S := G.T) Z, ∃ q, G.CubeOK (V q₀) (V' q₀') q ∧ G.NearB q c.val)
    (hJ : ∀ x ∈ G.T.ef ⁻¹' Z, ∀ μ, retainedTripleSource (S := G.T') (V' q₀') (s' q₀') (G.τ.σ μ) (G.τ.map x) =
      retainedTripleSource (S := G.T) (V q₀) (s q₀) μ x)
    (hH : ∀ ν, (op' q₀').H (zRowMap (Z' := Z') ν) = spaceMap hG hZX hZZ ((op q₀).H ν))
    (hH₀ : ∀ ν, (op' q₀').H₀ (zRowMap (Z' := Z') ν) = spaceMap hG hZX hZZ ((op q₀).H₀ ν))
    (hGr : ∀ g, (op' q₀').green (spaceMap hG hZX hZZ g) = spaceMap hG hZX hZZ ((op q₀).green g))
    (𝔟 : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ)
    (f : retainedTripleFineSpace (S := G.T) hG Z)
    (hB : landauFieldNorm (S := G.T) (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val ≤ a₅)
    (hf : landauFieldNorm (S := G.T) (V q₀) (fun _ => 1) f.val ≤ a₅ / 4) :
    tripleSolCan (S := G.T') hG Z' (V' q₀') (s' q₀') (op' q₀') (retainedLinearisingRadius G.T'.L c₄ κ κ' B) a₅
        (zRowMap (Z' := Z') 𝔟) (spaceMap hG hZX hZZ f) =
      spaceMap hG hZX hZZ (tripleSolCan (S := G.T) hG Z (V q₀) (s q₀) (op q₀)
        (retainedLinearisingRadius G.T.L c₄ κ κ' B) a₅ 𝔟 f) := by
  have hLL : G.T'.L = G.T.L := G.hL
  have hbox1 : ∀ x ∈ G.T.ef ⁻¹' Z, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 1) →
      ofs x w ∈ G.X ∧ ∀ μ, V' q₀' (G.τ.σ μ) (G.τ.map (ofs x w)) = V q₀ μ (ofs x w) :=
    fun x hx w hw => hbox x hx w (fun i => (hw i).trans (by norm_num))
  exact tripleSolCan_transport hFP hFP' hLL ha₅ h4 (spaceMap hG hZX hZZ) zRowMap hH hH₀ hGr
    (eventually_remainder_transport hG hZX hZZ hrow) zRowMap_analyticAt (zRowMap_lieC hZX hZZ) (layerNorm_zRowMap_le hZX hZZ)
    (u_spaceMap_le hG hZX hZZ) (quadOp_transport hG hZX hZZ hrow hJ hH)
    (fun X hX => grad_transport hG hZX hZZ hFP hFP' ha₅ h4 hbox hrow hJ hH X hX)
    (fieldNorm_spaceMap_le hG hZX hZZ hbox1) 𝔟 f hB hf


end WGrid
end GridMaps
end CoreLean
