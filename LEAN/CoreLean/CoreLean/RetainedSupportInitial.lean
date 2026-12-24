module

public import CoreLean.RetainedSupportDataDescent
public import CoreLean.RetainedMinimalOrbit

@[expose] public section

/-! The initial supported minimiser is the prescribed fine field. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  LatticePaths PairConcrete BlockFormDirichlet LayerBump SFBounds SupportCont
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

private theorem supported_initial_plaquette (S : SeqDom) (W : Set (Torus[S]))
    (V : LBond (S.truncate 0) → Matˣ) {ε : ℝ} (hP : RegularDataOn (S.truncate 0) W V ε)
    (i k : Fin 4) (x : Fine[S]) (hi : i ≠ k) (hx : PlaqIn (S.ef ⁻¹' W) i k x) :
    hs ((plaq (retainedInitialConfig S V) i k x : Mat) - 1) ≤ ε := by
  have hData := retained_initial_dataPlaquette S i k x hi
  have hCorners (a b : Bool) : levelPoint (S.truncate 0) 0 (dataCorner (S.truncate 0) 0 i k x a b) ∈ W := by
    change S.ef (x + (if a then unit (SequenceAverages.N0 S) i else 0) +
      (if b then unit (SequenceAverages.N0 S) k else 0)) ∈ W
    cases a <;> cases b
    · simpa only [Bool.false_eq_true, ite_false, add_zero, Set.mem_preimage] using hx.1
    · simpa only [Bool.false_eq_true, ite_false, ite_true, add_zero, Set.mem_preimage] using hx.2.2.1
    · simpa only [Bool.false_eq_true, ite_false, ite_true, add_zero, Set.mem_preimage] using hx.2.1
    · simpa only [ite_true, Set.mem_preimage] using hx.2.2.2
  have h := hP 0 i k x hData hCorners
  rwa [retained_initial_dataAtLevel] at h

/-- At the zero prefix the supported data fibre is a singleton. Its
regularity and criticality have the same constants as the initial torus step. -/
theorem retained_support_minimal_orbit_initial (hG : G.LieInput) (S : SeqDom) (W₀ : Set (Torus[S]))
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (V : LBond (S.truncate 0) → Matˣ)
    (hV : ∀ c, V c ∈ G.carrier) {ε : ℝ} (hε : 0 ≤ ε) (hP : RegularDataOn (S.truncate 0) W₀ V ε) :
    let T := S.truncate 0
    let W := S.ef ⁻¹' W₀
    let U := restrictSupport T W (retainedInitialConfig S V)
    SupportedMinimalField T hG W (6 * Real.sqrt N * ε) V U ∧ SupportedCriticalField T hG W U ∧
      ∀ Y ∈ SupportedDataFibre T W V, Y = U := by
  intro T W U
  let F := retainedInitialConfig S V
  let P := supportedConfigValue T W U
  have hNone : T.Ω 1 = ∅ := S.truncate_Ω_of_lt (by decide : 0 < 1)
  have hW : SupportCollar T W := fun _ y hy _ => by rw [hNone] at hy; exact False.elim hy
  have hGroup : ∀ b, U b ∈ G.carrier := fun b => hV (initialBond S b.val.1 b.val.2)
  have hU : LatticeKappa.IsGField G P := supportedConfigValue_isGField T G W U hGroup
  have hFibre : U ∈ SupportedDataFibre T W V := by
    intro c hc
    exact (supportSetting_restricted_data T W hW hRM F c hc).trans (congrFun (retained_initial_layerData S V) c)
  have hUnique (Y : SupportedConfig T W N) (hY : Y ∈ SupportedDataFibre T W V) : Y = U := by
    funext b
    let c := initialBond S b.val.1 b.val.2
    have he : initialFine T c = b.val.2 := crd_zero_emb T _
    have hi : c.val.2.2 = b.val.1 := rfl
    have hc : c ∈ retainedLayerBonds T (T.ef '' W) := (support_zero_row_retained T c rfl).mpr (by
      change (c.val.2.2, initialFine T c) ∈ supportBondSet T W
      rw [he, hi]
      exact b.property)
    have h := hY c hc
    change layerData T (supportedConfigValue T W Y) c = V c at h
    rw [support_layerData_zero T _ c rfl, he, hi] at h
    have hYval : supportedConfigValue T W Y b.val.1 b.val.2 = Y b := congrFun (support_config_restrict T W Y) b
    rw [← hYval]
    exact h
  have hPlaquettes (i k : Fin 4) (x : Fine[S]) (hi : i ≠ k) (hx : PlaqIn W i k x) :
      hs ((plaq P i k x : Mat) - 1) ≤ ε := by
    have hsame := support_plaq_local T P F i k x
      (fun b hb => support_config_value_on T W F b.1 b.2 ((supportPlaquetteLinks_inside T W i k x).mpr hx hb))
    rw [hsame]
    exact supported_initial_plaquette S W₀ V hP i k x hi hx
  let ε₀ := 6 * Real.sqrt N * ε
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hsN : 1 ≤ Real.sqrt (N : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hε₀ : ε ≤ ε₀ := le_mul_of_one_le_left hε (by linarith only [hsN])
  have hSpacing : sp T.L T.k 0 = a0 T := by simp only [sp, a0, pow_zero, one_mul]
  have hEmpty (j : ℕ) (hj : j ≠ 0) (x : Fine[S]) (hx : x ∈ T.toDomSeq.Ω j) : False := by
    have he := T.mem_toDomSeq_Ω.mp hx
    rw [S.truncate_Ω_of_lt (Nat.pos_of_ne_zero hj)] at he
    exact he
  have hReg : SupportedRegularField T hG W U ε₀ := by
    refine ⟨hGroup, ?_⟩
    change RetainedBaseFieldBounds (S := T) hG W P ε₀
    intro j _
    refine ⟨?_, ?_⟩
    · intro i k x hx
      by_cases hj : j = 0
      · subst j
        rw [hSpacing, div_self (a0_pos T).ne', one_pow, mul_one]
        by_cases hi : i = k
        · subst k
          rw [plaq_self, Units.val_one, sub_self, hs_zero]
          exact hε.trans hε₀
        · exact (hPlaquettes i k x hi ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩).trans hε₀
      · exact (hEmpty j hj x hx.1.2).elim
    · intro i x hx _ hStar
      by_cases hj : j = 0
      · subst j
        have hSamples (k : Fin 4) (hk : k ≠ i) (y : Fine[T])
            (hy : y ∈ ({x, x - unit _ k} : Finset (Fine[T]))) :
            hs ((plaq P k i y : Mat) - 1) ≤ ε := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with he | he
          · rw [he]
            exact hPlaquettes k i x hk (hStar k hk).1
          · rw [he]
            exact hPlaquettes k i _ hk (hStar k hk).2
        have hJ := current_plaquettes (aC T) hG hU.gauge i x hSamples
        have ha : ‖aC T‖ = a0 T := by rw [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos T).le]
        rw [ha, inv_pow, ← div_eq_mul_inv] at hJ
        rw [hSpacing]
        exact hJ
      · exact (hEmpty j hj x hx.2).elim
  refine ⟨⟨hFibre, hReg, ?_⟩, (retained_support_critical_iff T hG W hW hRM F).mp (retained_initial_critical hG S F), hUnique⟩
  intro Y hY _
  rw [hUnique Y hY]

end

end CoreLean.RetainedVariational
