module

public import CoreLean.DomainPair7
public import CoreLean.DomainPair9

@[expose] public section

/-! # `lem:domain-pair`(iv): `g(x) = w_B(y)^{−1}w_B(x)` on `□₀^{∼−2}`

BALABAN_CORE.tex (`959793639893`), proof of `lem:domain-pair`(iv), "the bounds of the derived minimiser": "Let `x` be
a site of `□^{∼3}`, in the block `Δ(y)` of a point `y` of `T^{(n+1)}`. This point lies within the distance `½La_n ⩽ Ma_n`
of `x`, in `□^{∼4}`, which lies in the top domains of `𝖲_□` and of `𝖲`; so `y` is a point of the top layers of both
sequences, with the same block and the same chains. … The transformation `x ↦ w_B(y)^{−1}w_B(x)` of the block therefore
satisfies the recursion of `g` and equals `id` at `y`, so that `g(x) = w_B(y)^{−1}w_B(x)`."

Here at the sites `x` of `□₀^{∼−2}` (which contains `□^{∼3}`, `cube3_subset_tildeNeg`), for `□₀ ⊂ Y^{∼−2}`:
* the determining block of `x` in the sequence `T_Y` of the charts (the minimal sequence of `Y` for `univSeq S n`) is
  a point `y` of the top layer `n + 1` (`block_of_tildeNeg_two_Y`; the layers below are empty, since the domains of
  `univSeq S n` up to `n + 1` are the torus), and `y` lies in `□₀^{∼−1}` (`near_tildeNeg_two`), at a distance
  `⩾ Ma_n > minDepth` from the complement of `□₀` (`tildeNeg_far`, `minDepth_lt`), hence in the top domain of the
  minimal sequence of `□₀` (`minimalDomain_deep`); so the two determining blocks agree (`cube_block_agree`);
* the chains of the two sequences agree step by step (`chainTransport_TY_DQ`), so the transports `W(y, x)` agree
  (`blockChainTransport_TY_DQ`);
* by `blockChainTransport_eq_axial` at the base `U₀` of the chart, which is in the axial gauge,
  `W(y, x) = w_B(y)^{−1}w_B(x)` (`cube_W_eq_wB`).
* `chainTransport_TY_DQ`, `cube_block_agree`, `blockChainTransport_TY_DQ`, `cube_W_eq_wB`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  StepCubes Transports RetainedAxialRepresentative SupportCont RetainedInteriorParentChain
  RetainedChainTransport RetainedAdmissiblePair

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Setting

variable {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (h27 : 27 ≤ S.R)
  (hmc : Q.mc ≤ S.mM) (Y Z : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))

local notation "TY" => retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.P.m₁
  Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.m₁_le)
local notation "DQ" => derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le Z

/-- **The chains of `T_Y` and of the minimal sequence of `Z` agree step by step.** -/
theorem chainTransport_TY_DQ (m : ℕ) (z : Site (nn (hS S) S.mT S.k m)) :
    ∀ (r : ℕ) (h : m + r ≤ S.k), RetainedChainTransport.chainTransport TY .mean V m z r h =
      RetainedChainTransport.chainTransport DQ .mean V m z r h := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro h
    simp only [RetainedChainTransport.chainTransport]
    refine congrArg₂ (· * ·) ?_ (ih _)
    have hc : RetainedInteriorParentChain.chainSite TY m z r = RetainedInteriorParentChain.chainSite DQ m z r := by
      clear ih h
      induction r with
      | zero => rfl
      | succ r ih' => simp only [RetainedInteriorParentChain.chainSite]; rw [ih']; rfl
    rw [hc]
    rfl

/-- **Equal determining blocks give equal transports `W(y, x)`.** -/
theorem blockChainTransport_TY_DQ (x : Site (SequenceAverages.N0 S))
    (hval : (determiningBlockOfFine DQ x).val.1 = (determiningBlockOfFine TY x).val.1) :
    blockChainTransport DQ V x = blockChainTransport TY V x := by
  have key : ∀ r₁ r₂ : ℕ, r₁ = r₂ → ∀ (h₁ : 0 + r₁ ≤ S.k) (h₂ : 0 + r₂ ≤ S.k),
      RetainedChainTransport.chainTransport DQ .mean V 0 x r₁ h₁ =
        RetainedChainTransport.chainTransport TY .mean V 0 x r₂ h₂ := by
    rintro r₁ _ rfl h₁ h₂
    exact (chainTransport_TY_DQ S Q n hn h27 hmc Y Z V 0 x r₁ h₁).symm
  unfold blockChainTransport
  exact key _ _ hval _ _

end Setting

/-- **At a site of `□₀^{∼−2}` the determining blocks of `T_Y` and of the minimal sequence of `□₀` agree**, a point of
the top layer `n + 1`. -/
theorem cube_block_agree {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k)
    (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (Y : Set (Tor (ellT S.L S.mT))) (k : Fin 4 → Fin (stepQ S n))
    (hY0 : cube0 S n k ⊆ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y) (x : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 (cube0 S n k)) :
    (determiningBlockOfFine (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) x).val =
      (determiningBlockOfFine (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27)
        Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27)
          Q.m₁_le)) x).val := by
  set TY := retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.P.m₁ Q.m₁_le
    (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.m₁_le) with hTY
  set DQ := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k) with hDQ
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  -- `x ∈ Y^{∼−2}`
  have hx0 : S.ef x ∈ cube0 S n k := tildeNeg_subset S hs hMpos hp _ (tilde_tildeNeg_two S hs hMpos hp _ (Or.inl hx))
  have hxY : S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y := hY0 hx0
  -- the block of `x` in `T_Y`
  have hY2 : Y ∩ (univSeq S n hn).Ω (n + 2) = ∅ := by
    have : (univSeq S n hn).Ω (n + 2) = ∅ := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
    rw [this]; exact inter_empty _
  obtain ⟨hjn, -, hdet⟩ := block_of_tildeNeg_two_Y (univSeq S n hn) n (Q.toUniv n hn) hn Y hY2 h27 hmc hM x hxY
  set p := determiningBlockOfFine TY x with hpdef
  have hxp : S.ef x ∈ S.Δy p.val := mem_determiningBlockOfFine TY x
  -- the block is of the top layer
  have hjn' : p.val.1 ≤ n + 1 := hjn
  have htop : p.val.1 = n + 1 := by
    by_contra hne
    have hlt : p.val.1 + 1 ≤ n + 1 := by omega
    have hΓ : p.val.2 ∈ (univSeq S n hn).Γ p.val.1 := hdet.2
    exact hΓ.2 (show p.val.2 ∈ (if p.val.1 + 1 ≤ n + 1 then univ else ∅) by rw [if_pos hlt]; trivial)
  have hΓ : p.val.2 ∈ (univSeq S n hn).Γ p.val.1 := hdet.2
  -- its centre is in the top domain of `□₀`
  have hdy : dist (S.ef x) p.val.2 ≤ sp S.L S.k p.val.1 / 2 := S.mem_Δ_dist hxp
  have hsp : sp S.L S.k p.val.1 ≤ gridSide S (S.L ^ S.mM) n := by
    rw [htop]
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have h2 : sp S.L S.k (n + 1) = S.L * sp S.L S.k n := by simp only [Lattices.sp, pow_succ]; ring
    have h3 : gridSide S (S.L ^ S.mM) n = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := rfl
    have hLM : (S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
      have hmM : 1 ≤ S.mM := by
        by_contra h0
        have h0' : S.mM = 0 := by omega
        rw [h0', pow_zero] at hM
        have := Nat.one_le_pow Q.mc S.L S.Lpos
        nlinarith only [hM, this]
      exact_mod_cast Nat.le_self_pow (by omega) S.L
    have h4 : 0 < sp S.L S.k n := Lattices.sp_pos S.Lpos n
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right hLM h4.le
  have hy1 : p.val.2 ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 (cube0 S n k) :=
    near_tildeNeg_two S hs hMpos hp hx (le_trans (le_of_eq (dist_comm _ _)) (by linarith only [hdy, hsp]))
  have hyD : p.val.2 ∈ minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (n + 1) :=
    minimalDomain_deep S Q.P.m₁ Q.mc (cube0 S n k) (n + 1) (by omega) _ fun w hw => by
      have h1 := minDepth_lt S (n := n) Q.m₁_le hM
      have h2 := tildeNeg_far S hs hMpos hp hy1 hw
      rw [gridSide_eq_stepSide] at h2
      linarith only [h1, h2]
  -- the block is a determining point of the minimal sequence of `□₀`
  have hTL : p.val.2 ∈ S.TL (n + 1) := by
    have h := hΓ.1.2
    rw [htop] at h
    exact h
  have hpv : p.val = (n + 1, p.val.2) := Prod.ext htop rfl
  have hdetD : p.val ∈ DQ.detSet := by
    rw [hpv]
    refine ⟨hn, ⟨⟨?_, hTL⟩, ?_⟩⟩
    · show p.val.2 ∈ (if n + 1 ≤ n + 1 then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (n + 1) else ∅)
      rw [if_pos le_rfl]
      exact hyD
    · show p.val.2 ∉ (if n + 1 + 1 ≤ n + 1 then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (n + 1 + 1) else ∅)
      rw [if_neg (by omega)]
      exact notMem_empty _
  have hD := determiningBlockOfFine_eq DQ x ⟨p.val, hdetD⟩ hxp
  rw [hD]

/-- **`W(y, x) = w_B(y)^{−1}w_B(x)` at the sites of `□₀^{∼−2}`** (see the module documentation). -/
theorem cube_W_eq_wB {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k)
    (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (Y : Set (Tor (ellT S.L S.mT))) (k : Fin 4 → Fin (stepQ S n))
    (hY0 : cube0 S n k ⊆ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y) :
    let SY := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    ∀ {U V : SupportedConfig TY Yf N} (d : SupportChart hG SY Q.P Q.m₁_le Y U V) (x : Site (SequenceAverages.N0 S)),
      S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 (cube0 S n k) →
      ∃ y : Site (SequenceAverages.N0 S),
        blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) d.critical x =
          (d.wB y)⁻¹ * d.wB x := by
  intro SY TY Yf U V d x hx
  have hval := cube_block_agree S Q n hn h27 hmc hM Y k hY0 x hx
  rw [blockChainTransport_TY_DQ S Q n hn h27 hmc Y (cube0 S n k) d.critical x (congrArg Prod.fst hval)]
  exact ⟨_, blockChainTransport_eq_axial TY (fun W : Matˣ => principalLog (W : Mat)) (supportedConfigValue TY Yf d.U₀) d.critical d.axial x⟩

end RetainedSmallField
end CoreLean

end
