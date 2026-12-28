module

public import CoreLean.UnitFormHolo
public import CoreLean.UnitLatticeIIIProof

@[expose] public section

/-! # `lem:unit-form-walks`(i): the objects of `def:unit-form` exist at the admissible pairs

BALABAN_CORE.tex, proof of `lem:unit-form-walks`, "The objects at an admissible pair": at a pair of `𝔔_Γ(□, 0)` the
maps of the unit lattice are defined near the support of `h_□` (`lem:unit-objects`). Here:

* `bondHyp_small`: for a configuration `𝐔 = e^{iB}U₀` on a set `Q` with `SmallWith` at the scale `n` and `α + α₁ < c`,
  the hypotheses of `lem:unit-maps` hold at every bond `c = (y, μ)` of `T^{(n+1)}` whose box `⋃_{z ∈ Δ'_c}Bⁿ(z)` lies
  in `Q`, for `V^{(n)} = Mⁿ(𝐔)` itself: `Mⁿ(𝐔) = e^{iX₀}W` on the bonds of `B¹(c)`, with `W = Mⁿ(U_g)` a gauge field
  with small plaquettes and `X₀` small in `𝔤^c` (`ulf_decomp`, `ulf_plaq`, `ulf_lieC`), so that `um_bondHyp` gives the
  bond hypothesis at `e^{iX₀}W`, which depends on the configuration on `B¹(c)` only (`bondHyp_congr`);
* `setting_exists`: at a pair admissible for a family `𝔔` with `𝔔(□, 0)` small on `□̃⁹`, every `c ∈ 𝖼(𝒪)` has a cube
  `□` with `h_□ ≠ 0` at the first end of `b₀(c)` (`Σ_□h_□² = 1`), which is in `𝒟_n` (`index_eq_of_hW`) and whose `□̃⁴`
  contains the box of `c` (`box_of_hW`); so the setting of the step (`stepSetting`: `V^{ref} = Mⁿ(𝐔)`, `c' = 𝖼(𝒪)`,
  `b' = 𝖻(𝒪)` with the blocks `B¹(c)`) exists;
* `setting_hyps`: such a setting has `c' = 𝖼(𝒪)` as a finite set and `𝖻^*(𝒪) ⊆ b'^*`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The bond hypothesis at `Mⁿ(𝐔)` for a configuration small on `Q`**, at the bonds of `T^{(n+1)}` whose box lies in
`Q`. The number `c` depends on `G`, `h` and `r_M`. -/
theorem bondHyp_small [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h)
    {rM : ℝ} (hrM : 0 < rM) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      SmallWith G S n Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (y : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4), (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ Q →
        ∃ (u : Site (nn (hS S) S.mT S.k n) → GLN) (A : Form1 N (nn (hS S) S.mT S.k n)),
          BondHyp G (hS S) rM y μ (Vq (hS S) S.mT S.k U n) u A := by
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp G hGc hN h hh
  obtain ⟨cp, hcp, hPl⟩ := ulf_plaq G hGc hN h hh
  obtain ⟨cl, hcl, hLie⟩ := ulf_lieC G hGc hN h hh
  obtain ⟨cb, hcb, hBH⟩ := um_bondHyp G hGc h hrM
  set K : ℝ := ((2 * h + 1 : ℕ) : ℝ) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set m : ℝ := min c₁ (min cp (min cl (min (cb / (20 + C)) (1 / (2 * (C + 1)))))) with hm
  have hm0 : 0 < m := lt_min hc₁ (lt_min hcp (lt_min hcl (lt_min (by positivity) (by positivity))))
  refine ⟨min (1 / 512) (m / K), lt_min (by norm_num) (by positivity), ?_⟩
  intro S hSh hlev n hn Q U0 B α α₁ hα hα₁ hsm hSW U hUQ y μ hbox
  subst hSh
  have hLK : (S.L : ℝ) ^ 2 = K := by rw [hK, L_eq S]
  have h512 : α ≤ 1 / 512 := by
    have := hsm.le.trans (min_le_left _ _); linarith
  have hKs : K * (α + α₁) < m := by
    have := hsm.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hK0] at this; linarith
  -- the numbers of the plaquette hypothesis at the gauge field `U_g`
  set α' : ℝ := (S.L : ℝ) ^ 2 * α with hα'd
  set α₁' : ℝ := (S.L : ℝ) ^ 2 * α₁ with hα₁'d
  have hs' : α' + α₁' = K * (α + α₁) := by rw [hα'd, hα₁'d, hLK]; ring
  have hα' : 0 ≤ α' := by positivity
  have hα₁' : 0 ≤ α₁' := by positivity
  have hsm1 : α' + α₁' < c₁ := by rw [hs']; exact hKs.trans_le (min_le_left _ _)
  have hsm2 : α' + α₁' < cp := by
    rw [hs']; exact hKs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsm3 : α' + α₁' < cl := by
    rw [hs']; exact hKs.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have r3 : m ≤ min (cb / (20 + C)) (1 / (2 * (C + 1))) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsm4 : α' + α₁' ≤ cb / (20 + C) := by
    rw [hs']; exact hKs.le.trans (r3.trans (min_le_left _ _))
  obtain ⟨Ug, hUg, hUgQ⟩ := WalkLocalTransports.smallWith_gField hSW
  have hPW := WalkLocalTransports.plaqWith_of_small G (n := n) (Nat.le_succ n) hSW hα hα₁ h512 hUgQ
  have hPg : ∀ κ x, x ∈ Q → x + unit _ κ ∈ Q → U κ x = AverageHolo.moveC Ug B κ x := fun κ x h1 h2 => by
    rw [hUQ κ x h1 h2]
    simp only [AverageHolo.moveC, hUgQ κ x h1 h2]
  have hblk : ∀ z ∈ DeltaP y (hS S), blockN S n z ⊆ Q := fun z hz w hw => hbox (Set.mem_biUnion hz hw)
  have hbb : ∀ ν z, BondBc y (hS S) μ ν z → blockN S n z ⊆ Q ∧ blockN S n (z + unit _ ν) ⊆ Q := fun ν z hz =>
    ⟨hblk z (inBc_deltaP hz.1), hblk _ (inBc_deltaP hz.2)⟩
  -- the frame `W = Mⁿ(U_g)`, a gauge field where it is `G`-valued
  set W : Config N (nn (hS S) S.mT S.k n) := gExt G (Vq (hS S) S.mT S.k Ug n) with hWd
  set X0 : Form1 N (nn (hS S) S.mT S.k n) := ulfX S n Ug B with hX0d
  have hdec : ∀ ν z, blockN S n z ⊆ Q → blockN S n (z + unit _ ν) ⊆ Q →
      Vq (hS S) S.mT S.k U n ν z = expU (Complex.I • X0 ν z) * W ν z ∧
      ‖X0 ν z‖ ≤ C * α₁' ∧ X0 ν z ∈ G.lieC ∧ Vq (hS S) S.mT S.k Ug n ν z ∈ G.carrier := by
    intro ν z h1 h2
    obtain ⟨e, hb, hV0⟩ := hDec S rfl n hn Q Ug hUg B α' α₁' hα' hα₁' hsm1 hPW ν z h1 h2
    have hG : Vq (hS S) S.mT S.k Ug n ν z ∈ G.carrier := by
      rw [hV0]; exact SFBounds.VBchain_mem _ _ _ G hGc _ hUg n ν z
    have hloc : Vq (hS S) S.mT S.k U n ν z = Vq (hS S) S.mT S.k (AverageHolo.moveC Ug B) n ν z :=
      WalkFamilies.Vq_local_blocks S hn hlev hPg h1 h2
    refine ⟨?_, hb, hLie S rfl n hn Q Ug hUg B α' α₁' hα' hα₁' hsm3 hPW ν z h1 h2, hG⟩
    rw [hloc, e, hWd, gExt_eq hG]
  -- the hypotheses of `lem:unit-maps` at `(W, X₀)`
  have hplaq : ∀ μ' ν' z, z ∈ DeltaP y (hS S) → z + unit _ μ' ∈ DeltaP y (hS S) →
      z + unit _ ν' ∈ DeltaP y (hS S) → z + unit _ μ' + unit _ ν' ∈ DeltaP y (hS S) →
      hs (((plaq W μ' ν' z : GLN) : Mat) - 1) ≤ 20 * α' := by
    intro μ' ν' z h0 h1 h2 h3
    have e3 : z + unit _ ν' + unit _ μ' = z + unit _ μ' + unit _ ν' := add_right_comm _ _ _
    have g1 := (hdec μ' z (hblk _ h0) (hblk _ h1)).2.2.2
    have g2 := (hdec ν' (z + unit _ μ') (hblk _ h1) (hblk _ h3)).2.2.2
    have g3 := (hdec μ' (z + unit _ ν') (hblk _ h2) (by rw [e3]; exact hblk _ h3)).2.2.2
    have g4 := (hdec ν' z (hblk _ h0) (hblk _ h2)).2.2.2
    rw [hWd, gExt_plaq_eq _ μ' ν' z g1 g2 g3 g4]
    exact hPl S rfl n hn Q Ug hUg B α' α₁' hα' hα₁' hsm2 hPW μ' ν' z (hblk _ h0) (hblk _ h1) (hblk _ h2)
      (hblk _ h3)
  have hXh : ∀ ν z, z ∈ DeltaP y (hS S) → z + unit _ ν ∈ DeltaP y (hS S) →
      X0 ν z ∈ G.lieC ∧ ‖X0 ν z‖ ≤ C * α₁' := fun ν z h1 h2 =>
    ⟨(hdec ν z (hblk _ h1) (hblk _ h2)).2.2.1, (hdec ν z (hblk _ h1) (hblk _ h2)).2.1⟩
  have hsum : 20 * α' + C * α₁' ≤ cb := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 20 + C)).1 hsm4
    nlinarith [mul_nonneg hC hα']
  obtain ⟨A, -, -, -, -, H⟩ := hBH (hlev n) y μ W X0 (20 * α') (C * α₁') (gExt_isG G _) hplaq hXh
    (by positivity) (by positivity) hsum
  -- the bond hypothesis at `e^{iX₀}W` is that at `Mⁿ(𝐔)`, which agree on the bonds of `B¹(c)`
  exact ⟨_, _, bondHyp_congr H (fun ν z hz => ((hdec ν z (hbb ν z hz).1 (hbb ν z hz).2).1).symm)
    (fun _ _ _ => rfl)⟩

end RetainedUnit

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The setting of the step exists at the admissible pairs** (`V^{ref} = Mⁿ(𝐔)`, `c' = 𝖼(𝒪)`, `b' = 𝖻(𝒪)` with the
blocks `B¹(c)`), for a family `𝔔` with `𝔔(□, 0)` small on `□̃⁹` with `α + α₁ < c`. -/
theorem setting_exists [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h)
    {rM : ℝ} (hrM : 0 < rM) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 3 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) → ∀ Φ : Quad (walkSeq S n mw hmw hC) N, Admissible hD RW 𝔔 Set.univ Φ →
      ∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
        σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
          (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n) := by
  obtain ⟨c, hc, hBH⟩ := RetainedUnit.bondHyp_small G hGc hN h hh hrM
  refine ⟨c, hc, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR3 RW 𝔔 h𝔔 Φ hΦ
  have hex : ∀ c' : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)), ∃ (u : Site (nn (hS S) S.mT S.k n) → GLN)
      (A : Form1 N (nn (hS S) S.mT S.k n)), c' ∈ cO S n →
        BondHyp G (hS S) rM (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1
          (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) u A := by
    intro c'
    by_cases hc' : c' ∈ cO S n
    · have hb := central_mem_bO S hn c' hc'
      -- a cube `□` with `h_□ ≠ 0` at the first end of `b₀(c')`
      obtain ⟨q, hW⟩ : ∃ q : {q : Cube (walkSeq S n mw hmw hC) hM hR // (toDomainsDirichlet _ hM hR hD).InD q},
          hWDir _ hM hR hD q.1 (LayerBump.initialFine (oldSeq S n) (lbOf hn (centralBond S n c') hb)) ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hs := hWDir_sum_D hD (x := LayerBump.initialFine (oldSeq S n) (lbOf hn (centralBond S n c') hb))
          (cm_mem_of_retained (retained_of_fromBO hn (stepIn_walk hmw hC hn hR) (fromBO_lbOf hn hb)))
        rw [Finset.sum_eq_zero (fun q _ => by rw [hall q]; ring)] at hs
        exact zero_ne_one hs
      have hcB : FromBO S n (lbOf hn (centralBond S n c') hb) := fromBO_lbOf hn hb
      have hcb : cb (hS S) S.mT S.k n c' = hcB.choose := (fromBO_choose_eq hcB rfl).symm
      have hbox := (box_of_hW S hn mw hmw hC hD hlev hR2 hRM hML q.1 q.2 _ hW hcB c' hcb).trans
        (CoreLean.WalkFamilies.enl_mono q.1 (show 4 ≤ 9 by norm_num))
      have hqn := index_eq_of_hW S hn mw hmw hC hD hR3 q.1 q.2 _ hcB hW
      obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB, hSW⟩ :=
        h𝔔 q.1 (hΦ q.1 0 q.2 (Nat.zero_le _) (Set.subset_univ _))
      rw [hqn] at hSW
      obtain ⟨u, A, H⟩ := hBH (walkSeq S n mw hmw hC) hSh hlev (n := n) hn.le hα hα₁ hαc hSW Φ.U hUB
        (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 hbox
      exact ⟨u, A, fun _ => H⟩
    · exact ⟨fun _ => 1, 0, fun h' => absurd h' hc'⟩
  choose u A hH using hex
  exact ⟨stepSetting S n hn (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) u A (fun c' hc' => hH c' hc'), rfl,
    fun c' => stepSetting_cset c', fun b => stepSetting_bset b⟩

open scoped Classical in
/-- **The hypotheses of `gammaS_zero_dat` at a setting with `c' = 𝖼(𝒪)` and `b' = bOext`**: `c'` is `𝖼(𝒪)` as a finite
set, and `𝖻^*(𝒪) ⊆ b'^*`. -/
lemma setting_hyps {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {rM : ℝ}
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (hcs : ∀ c, c ∈ σ.cset ↔ c ∈ cO S n)
    (hbs : ∀ b, b ∈ σ.bset ↔ b ∈ bOext S n) :
    σ.cset = Finset.univ.filter (· ∈ cO S n) ∧ ∀ b ∈ bStarO S n, b ∈ σ.bStar := by
  refine ⟨Finset.ext fun c => by rw [hcs c, Finset.mem_filter]; simp, fun b hb => ?_⟩
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨(hbs b).2 (Or.inl hb1), ?_⟩
  rintro ⟨c, hc, rfl⟩
  exact hb2 ⟨c, (hcs c).1 hc, rfl⟩

end WalkFamilies
end CoreLean

end
