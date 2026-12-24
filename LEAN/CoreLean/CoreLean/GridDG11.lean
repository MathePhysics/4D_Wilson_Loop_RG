module

public import CoreLean.GridDG9
public import CoreLean.GridDG10

@[expose] public section

/-! # `lem:derived-grid-maps`, DG6d: the regularity of the data

A data plaquette with corners in the support sits over a fine site of the support on the lattice of its level
(`upN_mem_of_corner`, `inLat_upN`). The coarse sites over a site of `X` and over its image carry corresponding data
plaquettes (`WGrid.dataPlaq_corr`) with equal plaquette values (`plaq_agree`, `WGrid.dataAtLevel_agree`), so the data
of configurations agreeing on the boxes about the sites of `X` are regular together
(`WGrid.supportedRegularData_iff`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational

variable {N : ℕ}

/-- The fine site below a coarse site is on the lattice of its level. -/
lemma inLat_upN (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (x : Site (nn (hS S) S.mT S.k j)) :
    InLat S.L j (upN (hS S) S.mT S.k j x) := by
  refine (inLat_iff S.Lpos (SequenceAverages.N0_eq S) _).2 ?_
  have h := RetainedGauge.levelPoint_mem_lattice S hj x
  rw [levelPoint_eq_ef S hj] at h
  exact h

/-- **A data plaquette with corners in `S.ef '' W` sits over a site of `W`.** -/
lemma upN_mem_of_corner (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) {W : Set (Site (SequenceAverages.N0 S))}
    {μ ν : Fin 4} {x : Site (nn (hS S) S.mT S.k j)}
    (h : levelPoint S j (dataCorner S j μ ν x false false) ∈ S.ef '' W) : upN (hS S) S.mT S.k j x ∈ W := by
  have e : dataCorner S j μ ν x false false = x := by
    rw [dataCorner_eq]
    have : cornerVec μ ν false false = 0 := by funext σ; simp [cornerVec]
    rw [this, GridMaps.ofs_zero]
  rw [e, levelPoint_eq_ef S hj] at h
  obtain ⟨y, hy, he⟩ := h
  rwa [← ef_inj he]

/-- **The plaquettes of configurations agreeing along `σ` agree.** -/
lemma plaq_agreeP {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'}
    {y : Site n} {y' : Site n'} (h : AgreeP σ V V' y y' 3) (μ ν : Fin 4) :
    plaq V' (σ μ) (σ ν) y' = plaq V μ ν y :=
  (plaq_agree h.toOn (σ μ) (σ ν)).trans (plaq_dirP σ V μ ν y)

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

/-- The sizes used at a level `j ≤ m`, from `24L^{m+1} < N₀`. -/
lemma dg_sizes {j : ℕ} (hjm : j ≤ m) {N0 : ℕ} (h : 24 * G.S.L ^ (m + 1) < N0) :
    2 * (G.S.L ^ j * (3 + 1)) < N0 ∧ 4 * G.S.L ^ j < N0 ∧
      2 * (G.S.L ^ (j - 1) * ((2 * SequenceAverages.hS G.T + 1) * 3 + 5 * SequenceAverages.hS G.T +
        (2 * SequenceAverages.hS G.T + 1) + 1 + 1)) < N0 := by
  have hL : 2 * SequenceAverages.hS G.T + 1 = G.S.L := by
    show 2 * ((G.S.L - 1) / 2) + 1 = G.S.L
    obtain ⟨r, hr⟩ := G.S.L_odd
    omega
  have hh : SequenceAverages.hS G.T ≤ G.S.L := by omega
  have hL1 : 1 ≤ G.S.L := G.S.Lpos
  have hpj : G.S.L ^ j ≤ G.S.L ^ (m + 1) := Nat.pow_le_pow_right hL1 (by omega)
  have hA : G.S.L ^ (j - 1) * G.S.L ≤ G.S.L ^ (m + 1) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right hL1 (by omega)
  have hA1 : G.S.L ^ (j - 1) ≤ G.S.L ^ (j - 1) * G.S.L := Nat.le_mul_of_pos_right _ G.S.Lpos
  refine ⟨by omega, by omega, ?_⟩
  rw [hL]
  have h1 : G.S.L ^ (j - 1) * (G.S.L * 3 + 5 * SequenceAverages.hS G.T + G.S.L + 1 + 1) ≤
      G.S.L ^ (j - 1) * (9 * G.S.L + 2) := Nat.mul_le_mul_left _ (by omega)
  have h2 : G.S.L ^ (j - 1) * (9 * G.S.L + 2) = 9 * (G.S.L ^ (j - 1) * G.S.L) + 2 * G.S.L ^ (j - 1) := by ring
  omega
end WGrid

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

/-- **The data of configurations agreeing on the boxes about the sites of `X` are regular together.** -/
theorem supportedRegularData_iff
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsz : 24 * G.S.L ^ (m + 1) < SequenceAverages.N0 G.T)
    (hsz' : 24 * G.S.L ^ (m + 1) < SequenceAverages.N0 G.T')
    (U : Config N (SequenceAverages.N0 (minimalSeq G.T m₁ mc Z m hm hmc)))
    (U' : Config N (SequenceAverages.N0 (minimalSeq G.T' m₁ mc Z' m hm' hmc')))
    (hagr : ∀ j, j ≤ m → ∀ x₀ ∈ G.X,
      AgreeP G.τ.σ U U' x₀ (G.τ.map x₀) (radL (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) j 3))
    (ε : ℝ) :
    SupportedRegularData (minimalSeq G.T m₁ mc Z m hm hmc) (G.T.ef ⁻¹' Z)
        (layerData (minimalSeq G.T m₁ mc Z m hm hmc) U) ε ↔
      SupportedRegularData (minimalSeq G.T' m₁ mc Z' m hm' hmc') (G.T'.ef ⁻¹' Z')
        (layerData (minimalSeq G.T' m₁ mc Z' m hm' hmc') U') ε := by
  -- data plaquettes exist only at the levels `j ≤ m`
  have hlev : ∀ {T₀ : SeqDom} {Z₀ : Set (Tor (ellT T₀.L T₀.mT))} (h₀ : m ≤ T₀.k) (h₁ : mc ≤ T₀.mT) {j : ℕ}
      {μ ν : Fin 4} {x : Site (nn (hS (minimalSeq T₀ m₁ mc Z₀ m h₀ h₁)) T₀.mT T₀.k j)},
      IsDataPlaquette (minimalSeq T₀ m₁ mc Z₀ m h₀ h₁) j μ ν x → j ≤ m := by
    intro T₀ Z₀ h₀ h₁ j μ ν x hp
    by_contra hlt
    obtain ⟨a, b, h⟩ := hp.2.2.1
    rw [minimalSeq_Ω_of_lt h₀ h₁ (by omega)] at h
    exact h
  have hof : ∀ {n : ℕ} (y : Site n), ofs y 0 = y := fun y => GridMaps.ofs_zero y
  constructor
  · intro hreg j μ' ν' x' hp' hw'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
    have hjm := hlev hm' hmc' hp'
    have hjk : j ≤ G.T.k := le_trans hjm hm
    have hjk' : j ≤ G.T'.k := le_trans hjm hm'
    have hx₀' := upN_mem_of_corner (minimalSeq G.T' m₁ mc Z' m hm' hmc') hjk' (hw' false false)
    have hx₀'' : upN (hS (minimalSeq G.T' m₁ mc Z' m hm' hmc')) (minimalSeq G.T' m₁ mc Z' m hm' hmc').mT (minimalSeq G.T' m₁ mc Z' m hm' hmc').k j x' ∈
        G.τ.map '' (G.T.ef ⁻¹' Z) := by rw [← hZZ]; exact hx₀'
    obtain ⟨x₀, hx₀Z, hx₀e⟩ := hx₀''
    have hx₀X := hZX hx₀Z
    have hlat' := GridMaps.inLat_upN (minimalSeq G.T' m₁ mc Z' m hm' hmc') hjk' x'
    rw [← hx₀e] at hlat'
    have hlat : InLat G.T.L j x₀ := by
      have h0 : InLat G.T'.L j (ofs (G.τ.map x₀) 0) := by rw [hof (G.τ.map x₀)]; exact hlat'
      have := (G.inLat_ofs_iff (le_trans hjm hmM) hjk hjk' hx₀X 0).2 h0
      rw [hof x₀] at this
      exact this
    have hx := upN_crd (minimalSeq G.T m₁ mc Z m hm hmc) j hjk x₀ hlat
    have hcorr := G.dataPlaq_corr hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX hjk hjk' (G.dg_sizes hjm hsz).2.1
      (G.dg_sizes hjm hsz').2.1 hx₀X hx hx₀e.symm μ ν
    obtain ⟨hp, hw⟩ := hcorr.2 ⟨hp', hw'⟩
    have hb := hreg j μ ν _ hp hw
    have hagree := G.dataAtLevel_agree hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX U U' (le_trans hjm hmM) hjk hjk' hx₀X
      hx hx₀e.symm (G.dg_sizes hjm hsz).1 (G.dg_sizes hjm hsz').1 (G.dg_sizes hjm hsz).2.2
      (G.dg_sizes hjm hsz').2.2 (hagr j hjm x₀ hx₀X)
    rw [plaq_agreeP hagree μ ν]
    exact hb
  · intro hreg j μ ν x hp hw
    have hjm := hlev hm hmc hp
    have hjk : j ≤ G.T.k := le_trans hjm hm
    have hjk' : j ≤ G.T'.k := le_trans hjm hm'
    obtain ⟨x₀, hx₀_def⟩ : ∃ x₀ : Site (SequenceAverages.N0 G.T), upN (hS (minimalSeq G.T m₁ mc Z m hm hmc)) (minimalSeq G.T m₁ mc Z m hm hmc).mT (minimalSeq G.T m₁ mc Z m hm hmc).k j x = x₀ := ⟨_, rfl⟩
    have hx₀Z : x₀ ∈ G.T.ef ⁻¹' Z := hx₀_def ▸ upN_mem_of_corner (minimalSeq G.T m₁ mc Z m hm hmc) hjk (hw false false)
    have hx₀X := hZX hx₀Z
    have hlat : InLat G.T.L j x₀ := hx₀_def ▸ GridMaps.inLat_upN (minimalSeq G.T m₁ mc Z m hm hmc) hjk x
    have hlat' : InLat G.T'.L j (G.τ.map x₀) := by
      have h0 : InLat G.T.L j (ofs x₀ 0) := by rw [hof x₀]; exact hlat
      have : InLat G.T'.L j (ofs (G.τ.map x₀) 0) := (G.inLat_ofs_iff (le_trans hjm hmM) hjk hjk' hx₀X 0).1 h0
      rw [hof (G.τ.map x₀)] at this
      exact this
    have hx' := upN_crd (minimalSeq G.T' m₁ mc Z' m hm' hmc') j hjk' (G.τ.map x₀) hlat'
    have hcorr := G.dataPlaq_corr hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX hjk hjk' (G.dg_sizes hjm hsz).2.1
      (G.dg_sizes hjm hsz').2.1 hx₀X hx₀_def hx' μ ν
    obtain ⟨hp', hw'⟩ := hcorr.1 ⟨hp, hw⟩
    have hb := hreg j (G.τ.σ μ) (G.τ.σ ν) _ hp' hw'
    have hagree := G.dataAtLevel_agree hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX U U' (le_trans hjm hmM) hjk hjk' hx₀X
      hx₀_def hx' (G.dg_sizes hjm hsz).1 (G.dg_sizes hjm hsz').1 (G.dg_sizes hjm hsz).2.2
      (G.dg_sizes hjm hsz').2.2 (hagr j hjm x₀ hx₀X)
    rw [← plaq_agreeP hagree μ ν]
    exact hb

end WGrid

end GridMaps
end CoreLean
