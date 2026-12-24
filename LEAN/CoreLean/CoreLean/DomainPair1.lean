module

public import CoreLean.LIIu
public import CoreLean.PolarisationChart

@[expose] public section

/-! # `lem:domain-pair`: the minimal sequence of `Y` as a localised sequence

BALABAN_CORE.tex (`959793639893`), proof of `lem:domain-pair`: "Let `𝖲` be the minimal sequence of `Y` of the order
`n + 1`, with the support `Y`". The sequence of `lem:layer-pair` is the sequence `𝖲_Y = {Ω_i ∩ Ω_i(Y)}` localised to
`Y` (`localisedSeq`); for the sequence `univSeq S n` whose domains are the torus up to the order `n + 1` (and empty
above) it is the minimal sequence of `Y` of the order `n + 1` (`localisedSeq_univ`): the cubes of `π^{M_c}_i` whose
centres are centres of cubes of the torus and of `Ω_i(Y)` are the cubes of `Ω_i(Y)`, `Ω_i(Y)` being a union of such
cubes (`cubesOf_gridCentres`). The setting `Q` of the section depends on `L`, `M_c`, and `M` only, and is that of
`univSeq S n` (`PairSetting.toUniv`). So the assertions of `lem:layer-pair` at `univSeq S n` are assertions on the
minimal sequence of `Y`.
* `cubesOf_gridCentres`, `univSeq`, `PairSetting.toUniv`, `localisedSeq_univ`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **A union of cubes of a grid is the union of the cubes of the grid which it contains.** -/
theorem cubesOf_gridCentres (S : SeqDom) {s : ℝ} {X : Set (Tor (ellT S.L S.mT))} (hX : IsCubeUnion S s X) :
    cubesOf S s (gridCentres S s X) = X := by
  obtain ⟨C, hC, rfl⟩ := hX
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    exact hc.2 hxc
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨c, ⟨hC hc, fun z hz => mem_iUnion₂.2 ⟨c, hc, hz⟩⟩, hxc⟩

/-- **The sequence whose domains are the torus up to the order `n + 1`.** -/
def univSeq (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k) : SeqDom where
  L := S.L
  L_odd := S.L_odd
  three_le_L := S.three_le_L
  k := S.k
  mT := S.mT
  one_le_mT := S.one_le_mT
  mM := S.mM
  mM_le := S.mM_le
  R := S.R
  one_le_R := S.one_le_R
  Ω := fun i => if i ≤ n + 1 then univ else ∅
  Ω_zero := by simp
  Ω_succ := by
    intro i
    by_cases h : i + 1 ≤ n + 1
    · simp only [h, (by omega : i ≤ n + 1), ite_true]; exact subset_univ _
    · simp only [h, ite_false]; exact empty_subset _
  Ω_top := fun j hj => ite_eq_right_of_eq_false _ _ (eq_false (by omega))
  cubes := by
    intro j hj1 hjk
    by_cases h : j ≤ n + 1
    · obtain ⟨C, hC, he⟩ := isCubeUnion_univ S S.mM j
      refine ⟨C, hC, ?_⟩
      simp only [h, ite_true]
      exact he
    · exact ⟨∅, empty_subset _, by simp [h]⟩
  sep := by
    intro j hj1 hjk hc hn'
    by_cases h : j ≤ n + 1
    · exfalso
      obtain ⟨x, hx⟩ := hc
      simp only [h, ite_true, compl_univ] at hx
      exact hx
    · exfalso
      obtain ⟨x, hx⟩ := hn'
      have hx' : x ∈ (if j + 1 ≤ n + 1 then (univ : Set (Tor (ellT S.L S.mT))) else ∅) := hx
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hx'
      exact hx'

/-- **The setting of the section for `univSeq S n`**: it depends on `L`, `m_T`, and `M` only. -/
def PairSetting.toUniv {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) :
    PairSetting hG (univSeq S n hn) :=
  ⟨Q.βd, Q.βd_pos, Q.βd_lt_one, Q.Br, Q.one_le_Br, Q.P, Q.mc, Q.mc_le, Q.m₁_le, Q.layer, Q.layer_M₁, Q.layer_R₂,
    Q.layer_R₁, Q.isMc, Q.layer_δ₂, Q.block, Q.κ₁, Q.one_le_κ₁, Q.block_L, Q.block_Mc, Q.block_R₁, Q.block_Mw,
    Q.block_RW, Q.isBlock⟩

omit [NeZero N] in
/-- The minimal domains read the lattice only. -/
theorem minimalDomain_univSeq (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k) (m₁ mc : ℕ) (Y : Set (Tor (ellT S.L S.mT))) :
    ∀ i, minimalDomain (univSeq S n hn) m₁ mc Y i = minimalDomain S m₁ mc Y i
  | 0 => rfl
  | 1 => rfl
  | i + 2 => by
      show minimalNext (univSeq S n hn) mc (i + 1) (minimalDomain (univSeq S n hn) m₁ mc Y (i + 1)) =
        minimalNext S mc (i + 1) (minimalDomain S m₁ mc Y (i + 1))
      rw [minimalDomain_univSeq S n hn m₁ mc Y (i + 1)]
      rfl

/-- **The localised sequence of `univSeq S n` is the minimal sequence of `Y` of the order `n + 1`.** -/
theorem localisedSeq_univ (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k) (m₁ mc : ℕ) (Y : Set (Tor (ellT S.L S.mT)))
    (hmc : mc ≤ S.mM) (h27 : 27 ≤ S.R) :
    localisedSeq (univSeq S n hn) m₁ mc (n + 1) Y hn hmc h27 =
      minimalSeq S m₁ mc Y (n + 1) hn (hmc.trans S.mM_le) := by
  unfold localisedSeq minimalSeq
  congr 1
  funext i
  unfold localisedDomain
  by_cases h0 : i = 0
  · subst h0; simp [minimalDomain]; rfl
  · by_cases h : i ≤ n + 1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
      have hu : (univSeq S n hn).Ω i = univ := ite_eq_left_of_eq_true _ _ (eq_true h)
      rw [hu]
      have e1 : gridCentres (univSeq S n hn) (gridSide (univSeq S n hn) ((univSeq S n hn).L ^ mc) i) univ ∩
          gridCentres (univSeq S n hn) (gridSide (univSeq S n hn) ((univSeq S n hn).L ^ mc) i)
            (minimalDomain (univSeq S n hn) m₁ mc Y i) =
          gridCentres S (gridSide S (S.L ^ mc) i) (minimalDomain S m₁ mc Y i) := by
        rw [minimalDomain_univSeq S n hn m₁ mc Y i]
        ext c
        exact ⟨fun hc => hc.2, fun hc => ⟨⟨hc.1, subset_univ _⟩, hc⟩⟩
      rw [e1]
      exact cubesOf_gridCentres S (minimalDomain_isCubeUnion S m₁ mc Y (by omega))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]; rfl

end RetainedSmallField
end CoreLean

end
