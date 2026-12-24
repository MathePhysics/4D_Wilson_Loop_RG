module

public import CoreLean.StepPairMin
public import CoreLean.RAF28
public import CoreLean.CubeCovGc
public import CoreLean.RAF7
public import CoreLean.RetainedStepMinimiser
public import CoreLean.RetainedInteriorStraddling

@[expose] public section

/-! # A step on the torus and the sequences `𝖲_j`

A step on the torus has `Ω_1 = ⋯ = Ω_{n+1} = 𝕋` and `Ω_i = ∅` for `i > n + 1`: its sequence has the domains of `𝖲_{n+1}`
(`fullSeq S (n + 1)`), and its old sequence those of `𝖲_n`. The critical and regular configurations are therefore those of
`𝖲_{n+1}` and `𝖲_n` (`critical_full`, `regular_full`), and by `pair_minimal_of_critical` the critical configurations of the
step are minimal with the number of the pair setting (`old_minimal_full`).
* `DomOK`, `setΩ`, `setΩ_transfer`: a sequence with other domains; a property of the domains holds for equal domains.
* `regular_next`: a configuration regular for the old sequence is regular for the new one, with a larger constant. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths RetainedVariational RetainedGauge WalkLocal
  MultiscaleAverages RetainedUnit AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The conditions of a sequence of domains for the numbers of `S`. -/
structure DomOK (S : SeqDom) (Ω' : ℕ → Set (Tor (ellT S.L S.mT))) : Prop where
  zero : Ω' 0 = univ
  succ : ∀ j, Ω' (j + 1) ⊆ Ω' j
  top : ∀ j, S.k < j → Ω' j = ∅
  cubes : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c
  sep : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty →
    ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))

/-- The sequence `S` with other domains. -/
def setΩ (S : SeqDom) (Ω' : ℕ → Set (Tor (ellT S.L S.mT))) (h : DomOK S Ω') : SeqDom :=
  { S with Ω := Ω', Ω_zero := h.zero, Ω_succ := h.succ, Ω_top := h.top, cubes := h.cubes, sep := h.sep }

lemma domOK_self (S : SeqDom) : DomOK S S.Ω := ⟨S.Ω_zero, S.Ω_succ, S.Ω_top, S.cubes, S.sep⟩

/-- A property of the domains holds for equal domains. -/
lemma setΩ_transfer (S : SeqDom) {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} (h' : DomOK S Ω') (h : S.Ω = Ω')
    (C : ∀ Ω'' : ℕ → Set (Tor (ellT S.L S.mT)), DomOK S Ω'' → Prop) : C S.Ω (domOK_self S) ↔ C Ω' h' := by
  subst h
  exact Iff.rfl

variable {G : GaugeGroup N} {S : SeqDom} {J : ℕ}

lemma domOK_full (S : SeqDom) {J : ℕ} (hJ : J ≤ S.k) : DomOK S (fullSeq S J hJ).Ω :=
  ⟨(fullSeq S J hJ).Ω_zero, (fullSeq S J hJ).Ω_succ, (fullSeq S J hJ).Ω_top, (fullSeq S J hJ).cubes, (fullSeq S J hJ).sep⟩

/-- The domains of a sequence which are the torus up to `J` and empty above. -/
lemma full_Ω (hJ : J ≤ S.k) (hΩ : ∀ i ≤ J, S.Ω i = univ) (hΩ' : ∀ i, J < i → S.Ω i = ∅) : S.Ω = (fullSeq S J hJ).Ω := by
  funext i
  show S.Ω i = if i ≤ J then univ else ∅
  split_ifs with h
  · exact hΩ i h
  · exact hΩ' i (not_le.1 h)

theorem critical_full (hG : G.LieInput) (hJ : J ≤ S.k) (hΩ : S.Ω = (fullSeq S J hJ).Ω) {U : Config N (SequenceAverages.N0 S)}
    (h : CriticalField S hG U) : CriticalField (fullSeq S J hJ) hG U :=
  (setΩ_transfer S (domOK_full S hJ) hΩ fun Ω'' h'' => CriticalField (setΩ S Ω'' h'') hG U).1 h

theorem regular_full (hG : G.LieInput) (hJ : J ≤ S.k) (hΩ : S.Ω = (fullSeq S J hJ).Ω) {U : Config N (SequenceAverages.N0 S)}
    {α : ℝ} (h : RegularField S hG U α) : RegularField (fullSeq S J hJ) hG U α :=
  (setΩ_transfer S (domOK_full S hJ) hΩ fun Ω'' h'' => RegularField (setΩ S Ω'' h'') hG U α).1 h

theorem layerBond_full (hJ : J ≤ S.k) (hΩ : S.Ω = (fullSeq S J hJ).Ω) {q : ℕ × Tor (ellT S.L S.mT) × Fin 4} :
    SequenceIndex.IsLayerBond S q ↔ SequenceIndex.IsLayerBond (fullSeq S J hJ) q :=
  setΩ_transfer S (domOK_full S hJ) hΩ fun Ω'' h'' => SequenceIndex.IsLayerBond (setΩ S Ω'' h'') q

/-- The bonds of the layers of `𝖲_J` have the scale `J`. -/
lemma full_scale (hJ : J ≤ S.k) (c : LBond (fullSeq S J hJ)) : c.val.1 = J := by
  obtain ⟨h1, h2, h3, h4, -⟩ := c.property
  have hle : c.val.1 ≤ J := by
    by_contra hc
    have e : (fullSeq S J hJ).Ω c.val.1 = ∅ := by
      show (if c.val.1 ≤ J then univ else ∅) = ∅
      simp only [hc, if_false]
    rw [e] at h3
    exact h3.elim (Set.notMem_empty _) (Set.notMem_empty _)
  by_contra hne
  have e : (fullSeq S J hJ).Ω (c.val.1 + 1) = univ := by
    show (if c.val.1 + 1 ≤ J then univ else ∅) = univ
    have : c.val.1 + 1 ≤ J := by omega
    simp only [this, if_true]
  rw [e] at h4
  exact h4 (Set.mem_univ _)

/-- **A configuration regular for the old sequence is regular for the new one**, with the constant `L³α`, if
`Ω_n = Ω_{n+1} = 𝕋`. -/
theorem regular_next {hG : G.LieInput} {n : ℕ} (hn : n + 1 ≤ S.k) (hΩ : ∀ i ≤ n + 1, S.Ω i = univ)
    (hΩ' : ∀ i, n + 1 < i → S.Ω i = ∅) {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 ≤ α)
    (hU : RegularField (oldSeq S n) hG U α) : RegularField S hG U ((S.L : ℝ) ^ 3 * α) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := zero_lt_one.trans_le hL1
  have hL3 : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ hL1
  have hαL : α ≤ (S.L : ℝ) ^ 3 * α := le_mul_of_one_le_left hα hL3
  have hn' : n ≤ S.k := by omega
  have hO : ∀ i ≤ n, (oldSeq S n).Ω i = univ := fun i hi => (oldSeq_Ω_le S hi).trans (hΩ i (by omega))
  refine ⟨hU.1, fun j hj => ?_⟩
  by_cases hjn : j ≤ n
  · obtain ⟨h1, h2⟩ := hU.2 j hj
    refine ⟨fun μ ν x hμν _ => (h1 μ ν x hμν ?_).trans (mul_le_mul_of_nonneg_right hαL (sq_nonneg _)), fun μ x _ _ =>
      (h2 μ x (by rw [hO j hjn]; trivial) (by rw [hO j hjn]; trivial)).trans
        (div_le_div_of_nonneg_right hαL (pow_nonneg (Lattices.sp_pos (k := S.k) S.Lpos j).le 3))⟩
    rw [hO j hjn]
    exact ⟨trivial, trivial, trivial, trivial⟩
  by_cases hj1 : j = n + 1
  · subst hj1
    obtain ⟨h1, h2⟩ := hU.2 n hn'
    have hsp : sp S.L S.k (n + 1) = S.L * sp S.L S.k n := by unfold sp; rw [pow_succ]; push_cast; ring
    have hs0 := Lattices.sp_pos (k := S.k) S.Lpos n
    refine ⟨fun μ ν x hμν _ => ?_, fun μ x _ _ => ?_⟩
    · refine (h1 μ ν x hμν (by rw [hO n le_rfl]; exact ⟨trivial, trivial, trivial, trivial⟩)).trans ?_
      have e : (S.L : ℝ) ^ 3 * α * (a0 S / sp S.L S.k (n + 1)) ^ 2 = S.L * (α * (a0 S / sp S.L S.k n) ^ 2) := by
        rw [hsp]; field_simp
      rw [e]
      exact le_mul_of_one_le_left (mul_nonneg hα (sq_nonneg _)) hL1
    · refine (h2 μ x (by rw [hO n le_rfl]; trivial) (by rw [hO n le_rfl]; trivial)).trans (le_of_eq ?_)
      show α / sp S.L S.k n ^ 3 = _
      rw [hsp]; field_simp
  · have e : S.Ω j = ∅ := hΩ' j (by omega)
    refine ⟨fun μ ν x _ hP => ?_, fun μ x hx _ => ?_⟩
    · have h : S.ef x ∈ S.Ω j := hP.1
      rw [e] at h
      exact absurd h (Set.notMem_empty _)
    · rw [e] at hx
      exact absurd hx (Set.notMem_empty _)

/-- **The configurations `U_n` of a step are minimal for `𝖲_n` with the number of the pair setting.** -/
theorem old_minimal_full {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ S.k)
    (hΩ : ∀ i ≤ n, S.Ω i = univ) {a : ℝ}
    (hPM : ∀ U : Config N (SequenceAverages.N0 S), RegularField (fullSeq S n hn) hG U a → CriticalField (fullSeq S n hn) hG U →
      (∀ c, layerData (fullSeq S n hn) U c ∈ G.carrier) →
      MinimalField (fullSeq S n hn) hG Q.P.aV0 (layerData (fullSeq S n hn) U) U)
    {U Un : Config N (SequenceAverages.N0 S)} (hR : RegularField (oldSeq S n) hG Un a) (hC : CriticalField (oldSeq S n) hG Un)
    {B' : Form1 N (nn (hS S) S.mT S.k n)} (hB' : ∀ μ x, B' μ x ∈ G.lie) (hUG : ∀ μ x, averaged S U n μ x ∈ G.carrier)
    (hA : averaged S Un n = moveC (averaged S U n) B') :
    MinimalField (fullSeq S n hn) hG Q.P.aV0
      (fun c => expU (Complex.I • B' c.val.2.2 (crd S n c.val.2.1)) * layerData (fullSeq S n hn) U c) Un := by
  have hO : (oldSeq S n).Ω = (fullSeq S n hn).Ω :=
    full_Ω (S := oldSeq S n) hn (fun i hi => (oldSeq_Ω_le S hi).trans (hΩ i hi)) fun i hi => oldSeq_Ω_gt S hi
  have hRf : RegularField (fullSeq S n hn) hG Un a := regular_full (S := oldSeq S n) hG hn hO hR
  have hCf : CriticalField (fullSeq S n hn) hG Un := critical_full (S := oldSeq S n) hG hn hO hC
  have hd : layerData (fullSeq S n hn) Un =
      fun c => expU (Complex.I • B' c.val.2.2 (crd S n c.val.2.1)) * layerData (fullSeq S n hn) U c := by
    funext c
    obtain ⟨⟨j, y, μ⟩, hc⟩ := c
    obtain rfl : j = n := full_scale hn ⟨⟨j, y, μ⟩, hc⟩
    show averaged S Un j μ (crd S j y) = _
    rw [hA]
    rfl
  have hm := hPM Un hRf hCf fun c => by
    rw [hd]
    obtain ⟨⟨j, y, μ⟩, hc⟩ := c
    obtain rfl : j = n := full_scale hn ⟨⟨j, y, μ⟩, hc⟩
    exact G.carrier.mul_mem (expU_mem_of_lie (hB' _ _)) (hUG _ _)
  rwa [hd] at hm

end RetainedSmallField
end CoreLean

end

end
