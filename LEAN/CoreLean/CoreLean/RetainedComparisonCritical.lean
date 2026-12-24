module

public import CoreLean.RetainedCriticalRegularUniform
public import CoreLean.RetainedSupportRestrictionProof

@[expose] public section

/-! Transfer of the physical critical equation to a nested sequence. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RelativeAverage
  MultiscaleAverages LatticePaths SFBounds PairConcrete WalkLocal BlockHolonomies ConcretePairing SupportCont
  SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

/-- The common fine lattice of two descriptions of the same torus. -/
theorem retained_comparison_lattice_size (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT = T.mT) :
    SequenceAverages.N0 S = SequenceAverages.N0 T := by
  rw [N0_eq S, N0_eq T, hL, hk, hm]

private theorem comparison_period_reduction {n n' : ℕ} (he : n = n') (hd : n ∣ n')
    (x : Site n') : criticalRegularPeriodReduction hd x = he.symm ▸ x := by
  subst n'
  funext i
  change ZMod.castHom hd (ZMod n) (x i) = x i
  rw [ZMod.castHom_apply, ZMod.cast_id]

private theorem comparison_cast_cancel {n n' : ℕ} (he : n = n') (x : Site n') :
    (he ▸ (he.symm ▸ x : Site n) : Site n') = x := by
  subst n'
  rfl

theorem comparison_cast_config_apply {n n' : ℕ} (he : n = n') (U : Config N n)
    (i : Fin 4) (x : Site n') : (he ▸ U : Config N n') i x = U i (he.symm ▸ x) := by
  subst n'
  rfl

private theorem comparison_cast_form_apply {n n' : ℕ} (he : n = n') (A : Form1 N n')
    (i : Fin 4) (x : Site n) : (he.symm ▸ A : Form1 N n) i x = A i (he ▸ x) := by
  subst n'
  rfl

private theorem comparison_cast_form_cancel {n n' : ℕ} (he : n = n') (A : Form1 N n') :
    (he ▸ (he.symm ▸ A : Form1 N n) : Form1 N n') = A := by
  subst n'
  rfl

private theorem comparison_pair_transport {n n' : ℕ} [NeZero n] [NeZero n']
    (he : n = n') (hG : G.LieInput) (a : ℂ) (U : Config N n) (A : Form1 N n) :
    pairForm1 a (he ▸ A : Form1 N n') (current a hG (he ▸ U : Config N n')) =
      pairForm1 a A (current a hG U) := by
  subst n'
  rfl

private theorem comparison_period_push {n n' : ℕ} [NeZero n] [NeZero n']
    (he : n = n') (hd : n ∣ n') (A : Form1 N n) :
    criticalRegularPeriodPush hd (he ▸ A) = A := by
  subst n'
  classical
  funext i x
  unfold criticalRegularPeriodPush
  have hRed (y : Site n) : criticalRegularPeriodReduction hd y = y :=
    comparison_period_reduction rfl hd y
  simp [Finset.sum_filter, hRed]

/-- The averaging kernel of the finer sequence is contained in the
kernel of the original sequence on the same physical field. -/
theorem retained_comparison_nested_kernel (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT = T.mT)
    (U : Cfg[S]) (A : Forms[S]) :
    let hN := retained_comparison_lattice_size S T hL hk hm
    let U' : Cfg[T] := hN ▸ U
    let A' : Forms[T] := hN ▸ A
    (∀ j (x : Fine[S]), T.ef (hN ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    Qseq T (fun _ => True) logUnit U' A' = 0 →
    Qseq S (fun _ => True) logUnit U A = 0 := by
  intro hN U' A' hNested hQ
  let red := criticalRegularSequenceReduction S T hL hk hm.le
  let d := critical_regular_sequence_period_dvd S T hL hk hm.le
  have hRed (z : Fine[T]) : red 0 z = (hN.symm ▸ z : Fine[S]) :=
    comparison_period_reduction hN (d 0) z
  have hMap (j : ℕ) (z : Fine[T]) (hz : T.ef z ∈ T.Ω j) : S.ef (red 0 z) ∈ S.Ω j := by
    apply hNested j (red 0 z)
    rwa [hRed, comparison_cast_cancel]
  have hDomains (j : ℕ) (hj : j ≤ T.k) (x : Site (MultiscaleAverages.nn (hS T) T.mT T.k j))
      (hx : levelPoint T j x ∈ T.Ω (j + 1)) :
      levelPoint S j (red j x) ∈ S.Ω (j + 1) := by
    obtain ⟨h₀, h₁⟩ := critical_regular_level_fine_projection S T hL hk hm.le hj x
    rw [← h₁]
    exact hMap _ _ (h₀.symm ▸ hx)
  have hU (i : Fin 4) (z : Fine[T]) : U' i z = U i (red 0 z) := by
    rw [hRed]
    exact comparison_cast_config_apply hN U i z
  have h := critical_regular_transfer_kernel S T hL hk hm.le U U' A' T.k le_rfl
    (T.Ω_top (T.k + 1) (by omega)) hDomains Set.univ Set.univ (fun _ _ _ _ => Set.mem_univ _)
    (fun i z _ _ => hU i z) (fun _ _ h => (h (Set.mem_univ _)).elim) hQ
  change Qseq S (fun _ => True) logUnit U (criticalRegularPeriodPush (d 0) A') = 0 at h
  rw [show criticalRegularPeriodPush (d 0) A' = A from comparison_period_push hN (d 0) A] at h
  exact h

/-- The restriction of a critical field is critical for the nested
sequence, including when the original field is given on a support. -/
theorem retained_comparison_restrict_critical (S T : SeqDom) (hG : G.LieInput)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT = T.mT)
    (W₁ : Set (Fine[S])) (W : Set (Fine[T])) (U : Cfg[S])
    (hW₁ : SupportCollar S W₁) (hW : SupportCollar T W)
    (hRM₁ : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM) :
    let hN := retained_comparison_lattice_size S T hL hk hm
    let U' : Cfg[T] := hN ▸ U
    (∀ j (x : Fine[S]), T.ef (hN ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    SupportedCriticalField S hG W₁ (restrictSupport S W₁ U) →
    SupportedCriticalField T hG W (restrictSupport T W U') := by
  intro hN U' hNest hCritical
  apply (retained_support_critical_iff T hG W hW hRM U').mp
  have hCriticalS := (retained_support_critical_iff S hG W₁ hW₁ hRM₁ U).mpr hCritical
  intro A hA hQ
  let B : Forms[S] := hN.symm ▸ A
  have hB : (hN ▸ B : Forms[T]) = A := comparison_cast_form_cancel hN A
  have hLie : ∀ i x, B i x ∈ G.lie := by
    intro i x
    change ((hN.symm ▸ A : Forms[S]) i x) ∈ G.lie
    rw [comparison_cast_form_apply hN]
    exact hA i _
  have hQ' := retained_comparison_nested_kernel S T hL hk hm U B hNest (hB.symm ▸ hQ)
  have hPair := hCriticalS B hLie hQ'
  have ha : aC T = aC S := congrArg (fun a : ℝ => (a : ℂ)) (congrArg₂ eta hL.symm hk.symm)
  rw [← hB, ha]
  exact (comparison_pair_transport hN hG (aC S) U B).trans hPair

private theorem comparison_cast_add_unit {n n' : ℕ} (he : n = n') (x : Site n') (i : Fin 4) :
    (he.symm ▸ (x + unit _ i) : Site n) = (he.symm ▸ x : Site n) + unit _ i := by
  subst n'
  rfl

private theorem comparison_cast_sub_unit {n n' : ℕ} (he : n = n') (x : Site n') (i : Fin 4) :
    (he.symm ▸ (x - unit _ i) : Site n) = (he.symm ▸ x : Site n) - unit _ i := by
  subst n'
  rfl

private theorem comparison_cast_plaquette {n n' : ℕ} [NeZero n] [NeZero n']
    (he : n = n') (U : Config N n) (i k : Fin 4) (x : Site n') :
    plaq (he ▸ U : Config N n') i k x = plaq U i k (he.symm ▸ x) := by
  subst n'
  rfl

private theorem comparison_cast_current {n n' : ℕ} [NeZero n] [NeZero n']
    (he : n = n') (hG : G.LieInput) (a : ℂ) (U : Config N n) (i : Fin 4) (x : Site n') :
    current a hG (he ▸ U : Config N n') i x = current a hG U i (he.symm ▸ x) := by
  subst n'
  rfl

/-- The physical local regularity bounds pass from a sequence and its
support to a nested sequence on a smaller support. -/
theorem retained_comparison_restrict_regular (S T : SeqDom) (hG : G.LieInput)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT = T.mT)
    (W₁ : Set (Fine[S])) (W : Set (Fine[T])) (U : Cfg[S]) (α : ℝ)
    (hBounds : RetainedBaseFieldBounds hG W₁ U α)
    (hLinks : ∀ i x, x ∈ bondsOf W₁ i → U i x ∈ G.carrier) :
    let hN := retained_comparison_lattice_size S T hL hk hm
    let U' : Cfg[T] := hN ▸ U
    (∀ j (x : Fine[S]), T.ef (hN ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    (∀ x : Fine[T], x ∈ W → (hN.symm ▸ x : Fine[S]) ∈ W₁) →
    SupportedRegularField T hG W (restrictSupport T W U') α := by
  intro hN U' hNest hW
  let red (x : Fine[T]) : Fine[S] := hN.symm ▸ x
  have hStep (x : Fine[T]) (i : Fin 4) : red (x + unit _ i) = red x + unit _ i :=
    comparison_cast_add_unit hN x i
  have hBack (x : Fine[T]) (i : Fin 4) : red (x - unit _ i) = red x - unit _ i :=
    comparison_cast_sub_unit hN x i
  have hMap (j : ℕ) (x : Fine[T]) (hx : x ∈ W ∩ T.toDomSeq.Ω j) : red x ∈ W₁ ∩ S.toDomSeq.Ω j := by
    refine ⟨hW x hx.1, S.mem_toDomSeq_Ω.mpr ?_⟩
    apply hNest j (red x)
    rw [show (hN ▸ red x : Fine[T]) = x from comparison_cast_cancel hN x]
    exact T.mem_toDomSeq_Ω.mp hx.2
  have hPlaq {P : Set (Fine[T])} {Q : Set (Fine[S])} (hPQ : ∀ z ∈ P, red z ∈ Q)
      (i k : Fin 4) (x : Fine[T]) (hx : PlaqIn P i k x) : PlaqIn Q i k (red x) := by
    exact ⟨hPQ _ hx.1,
      hStep x i ▸ hPQ _ hx.2.1, hStep x k ▸ hPQ _ hx.2.2.1,
      (by rw [← hStep, ← hStep]; exact hPQ _ hx.2.2.2)⟩
  have hStar (i : Fin 4) (x : Fine[T]) (hx : Six (PlaqIn W) i x) : Six (PlaqIn W₁) i (red x) := by
    intro k hk
    obtain ⟨h₁, h₂⟩ := hx k hk
    exact ⟨hPlaq hW k i x h₁, hBack x k ▸ hPlaq hW k i (x - unit _ k) h₂⟩
  have ha : a0 T = a0 S := congrArg₂ eta hL.symm hk.symm
  have hsp (j : ℕ) : sp T.L T.k j = sp S.L S.k j :=
    congrArg₂ (fun l k => sp l k j) hL.symm hk.symm
  refine ⟨?_, ?_⟩
  · intro b
    obtain ⟨⟨i, x⟩, hx⟩ := b
    change x ∈ W ∧ x + unit _ i ∈ W at hx
    change U' i x ∈ G.carrier
    rw [show U' i x = U i (red x) from comparison_cast_config_apply hN U i x]
    exact hLinks i (red x) ⟨hW _ hx.1, hStep x i ▸ hW _ hx.2⟩
  rw [supportedConfigValue_restrictSupport]
  intro j hj
  have hjS : j ≤ S.k := hj.trans_eq hk.symm
  refine ⟨?_, ?_⟩
  · apply currentSupportExtension_plaquettes T Set.inter_subset_left
    intro i k x hx
    rw [comparison_cast_plaquette hN U i k x, ha, hsp]
    exact (hBounds j hjS).1 i k (red x) (hPlaq (hMap j) i k x hx)
  · intro i x hx hx' hs
    rw [← supportCurrent_eq_at_star T hG W (currentSupportExtension T W U') i x hs,
      currentSupportExtension_current T hG i x,
      supportCurrent_eq_at_star T hG W U' i x hs,
      show aC T = (a0 S : ℂ) from congrArg (fun a : ℝ => (a : ℂ)) ha, hsp]
    have hCurrent : current (a0 S : ℂ) hG U' i x = current (a0 S : ℂ) hG U i (red x) :=
      comparison_cast_current hN hG _ U i x
    rw [hCurrent]
    exact (hBounds j hjS).2 i (red x) (hMap j x hx) (hStep x i ▸ hMap j (x + unit _ i) hx') (hStar i x hs)

end

end CoreLean.RetainedVariational
