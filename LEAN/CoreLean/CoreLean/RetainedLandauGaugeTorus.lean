module

public import CoreLean.RetainedLandauGaugeInduction
public import CoreLean.RetainedLandauSteps
public import CoreLean.RetainedInteriorAveragesComplete
public import CoreLean.RetainedLandauConstraintDataBound

@[expose] public section

/-! The axial-to-Landau theorem for wide Dirichlet domains and the torus. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete
open Blocks SFBounds WalkLocal WalkBridge RetainedInteriorAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

-- Choose the common smallness constants before forming any prefix.
/-- The axial-to-Landau theorem with the two summation thresholds written explicitly. -/
theorem retained_landau_gauge_on_domain (R : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ mW : ℕ, ∃ r c₅ B₂ : ℝ, 0 < r ∧ 0 < c₅ ∧ 0 ≤ B₂ ∧
    ∀ S : SeqDom, S.L = R.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
      10 * S.L ^ S.mM < S.L ^ S.mT →
      (∀ m ≤ S.k, (S.truncate m).toContSeq.r1 (1 / 2) (r / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) →
      32 * Real.log S.L / r ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
    ∀ (U₀ U : Cfg[S]) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
      RegularField S hG U₀ α₀ → RegularField S hG U α₀ →
      (∀ m ≤ S.k, (S.truncate m).toDomSeq.RegWide G S.mM U₀ α₀ Set.univ) →
      InAxialGauge S .mean U₀ U →
      (∀ c : LBond S, ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) →
      ((S.L : ℝ) ^ S.mM + 1) * α₀ + α₁ ≤ c₅ →
      RetainedLandauGaugeAt S hG ΩD U₀ U (α₀ + α₁) B₂ := by
  classical
  obtain ⟨mW, r, cₐ, Cₐ, B, hmW₂, hr, hcₐ, hC, hB, hSteps⟩ :=
    retained_landau_steps R G hG hGc hconn
  obtain ⟨r₀, hr₀, hInitial⟩ := retained_landau_initial G hG hGc
  let h := hS R
  have hh : 1 ≤ h := by have := R.three_le_L; dsimp only [h, hS]; omega
  obtain ⟨c₂, cax, ρI, hc₂, hcax, hρI, hInterior⟩ := retained_interior_averages hG hGc h hh
  obtain ⟨ρC, cRep, hρC, hcRep, hRecover⟩ := retained_layerRepresentative_constraint G hGc hG h hh
  obtain ⟨c₀, cR, C_R, hc₀, hcR, hCR, hRows⟩ := gauge_apriori_layer_data G hGc hconn h hh
  let L := (R.L : ℝ)
  let B₂ := max B (18 * Real.pi)
  let K := 2 + 48 * Real.pi * L + 5 * L ^ 2 * (59 * Real.sqrt N)
  let D := Cₐ * B₂ * K
  let weights : Finset ℝ := {1, K, 2 * L ^ 2 + K, 400 * Real.sqrt N * L ^ 2, 24 * Real.pi * L,
    max 1 (max B₂ (Cₐ * B₂)) * K, 4 * L * D, 2 * (2 * L + C_R) * D, Cₐ * (1 + D) * D}
  have hOne : (1 : ℝ) ∈ weights := Finset.mem_insert_self _ _
  obtain ⟨F, hW⟩ : ∃ F : ℝ, ∀ {q : ℝ}, q ∈ weights → q ≤ F :=
    ⟨weights.sup' ⟨1, hOne⟩ id, fun {_} hq => Finset.le_sup' id hq⟩
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast R.Lpos
  have hB₂ : 0 ≤ B₂ := hB.trans (le_max_left _ _)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨η, hη, hηA, hη₂, hηAx, hηI, hηC, hηRep, hη₀, hηQ, hηR, hη1, hηLog⟩ :
      ∃ η : ℝ, 0 < η ∧ η ≤ cₐ ∧ η ≤ c₂ ∧ η ≤ cax ∧ η ≤ ρI ∧ η ≤ ρC ∧ η ≤ cRep ∧ η ≤ r₀ ∧
        η ≤ c₀ ∧ η ≤ cR ∧ η ≤ 1 ∧ η ≤ Real.log 2 := by
    refine ⟨min cₐ (min c₂ (min cax (min ρI (min ρC (min cRep
      (min r₀ (min c₀ (min cR (min 1 (Real.log 2)))))))))), by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  have hF : 0 < F := zero_lt_one.trans_le (hW hOne)
  refine ⟨mW, r, η / F, B₂, hr, div_pos hη hF, hB₂, ?_⟩
  intro S hSL hmW hR hTor hSum hLog ΩD hDomain hGrid U₀ U α₀ α₁ hα₀ hα₁ hU₀ hU hWide hAx hData hSize
  let ε := α₀ + α₁
  let α' := interiorRadius S N α₀ α₁
  have hε : 0 ≤ ε := add_nonneg hα₀ hα₁
  have hα₀ε : α₀ ≤ ε := le_add_of_nonneg_right hα₁
  have hα₁ε : α₁ ≤ ε := le_add_of_nonneg_left hα₀
  have hSLr : (S.L : ℝ) = L := congrArg (fun n : ℕ => (n : ℝ)) hSL
  have hSeq : hS S = h := by simp only [hS, hSL, h]
  have hεSize : ε ≤ η / F := by
    have h := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM + 1 from le_add_of_nonneg_left (by positivity)) hα₀
    simpa only [ε, one_mul] using (add_le_add h (le_refl α₁)).trans hSize
  have hSmall {q : ℝ} (hq : q ∈ weights) : q * ε ≤ η := by
    refine (mul_le_mul_of_nonneg_right (hW hq) hε).trans ?_
    simpa only [mul_comm] using (le_div_iff₀ hF).1 hεSize
  have hεη : ε ≤ η := by simpa only [one_mul] using hSmall hOne
  have hαle : α₁ ≤ α' := by
    have he : (1 : ℝ) ≤ 1 + 48 * Real.pi * (S.L : ℝ) := le_add_of_nonneg_right (by positivity)
    exact (le_mul_of_one_le_left hα₁ he).trans (le_add_of_nonneg_right (by positivity))
  have hαK : α₀ + α' ≤ K * ε := by
    have h := add_nonneg (mul_nonneg (show 0 ≤ 1 + 48 * Real.pi * L by positivity) hα₀)
      (mul_nonneg (show 0 ≤ 1 + 5 * L ^ 2 * (59 * Real.sqrt N) by positivity) hα₁)
    dsimp only [α', interiorRadius, K, ε]
    rw [hSLr]
    nlinarith only [h]
  have hRm : 5 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 5 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hsmall0 : 2 * α₀ ≤ ρI / (200 * Real.sqrt N * (S.L : ℝ) ^ 2) := by
    rw [hSLr]
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ = (400 * Real.sqrt N * L ^ 2) * α₀ := by ring
      _ ≤ (400 * Real.sqrt N * L ^ 2) * ε :=
        mul_le_mul_of_nonneg_left hα₀ε (by positivity)
      _ ≤ _ := (hSmall
          (by simp only [weights, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])).trans hηI
  have hsmall1 : α₁ ≤ ρI / (24 * Real.pi * (S.L : ℝ)) := by
    rw [hSLr]
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm α₁]
    exact (mul_le_mul_of_nonneg_left hα₁ε (by positivity)).trans
      ((hSmall
        (by simp only [weights, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])).trans hηI)
  have hsmallAx : 2 * (S.L : ℝ) ^ 2 * α₀ + α' ≤ cax := by
    rw [hSLr]
    have h₁ := mul_le_mul_of_nonneg_left hα₀ε (show 0 ≤ 2 * L ^ 2 by positivity)
    have h₂ : α' ≤ K * ε := (le_add_of_nonneg_left hα₀).trans hαK
    have h₃ : (2 * L ^ 2 + K) * ε ≤ η :=
      hSmall (by simp only [weights, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
    exact (by nlinarith only [h₁, h₂, h₃] : 2 * L ^ 2 * α₀ + α' ≤ η).trans hηAx
  have hInteriorS := hInterior S hSeq U₀ U α₀ α₁ hRm hU₀ hU hAx hData hα₀ hα₁
    (hα₀ε.trans (hεη.trans hη₂)) hsmall0 hsmall1 hsmallAx
  let α (m : ℕ) := if m = S.k then α₁ else α'
  have hαlow (m : ℕ) : α₁ ≤ α m := by
    unfold α
    split_ifs <;> first | exact le_rfl | exact hαle
  have hαhigh (m : ℕ) : α m ≤ α' := by
    unfold α
    split_ifs <;> first | exact le_rfl | exact hαle
  have hαBound (m : ℕ) : α₀ + α m ≤ K * ε :=
    (add_le_add (le_refl α₀) (hαhigh m)).trans hαK
  have hα'η : α' ≤ η :=
    ((le_add_of_nonneg_left hα₀).trans hαK).trans
      (hSmall (by simp only [weights, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  let CloseData (T : SeqDom) (V₀ V : Cfg[T]) (δ : ℝ) := ∀ c : LBond T,
    ‖((layerData T V c * (layerData T V₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ δ
  have hFullData : CloseData (S.truncate S.k) U₀ U α₁ := by
    have changeSeq {T T' : SeqDom} (e : T = T') (V₀ V : Cfg[T])
        (hClose : CloseData T V₀ V α₁) :
        CloseData T' (cast (congrArg (fun F => Cfg[F]) e) V₀)
          (cast (congrArg (fun F => Cfg[F]) e) V) α₁ := by
      cases e
      exact hClose
    have h := changeSeq (truncate_full S).symm U₀ U hData
    have hCast (V : Cfg[S]) :
        cast (congrArg (fun F => Cfg[F]) (truncate_full S).symm) V = V := cast_eq _ _
    exact Eq.mp (congrArg₂ (fun V₀ V => CloseData (S.truncate S.k) V₀ V α₁)
      (hCast U₀) (hCast U)) h
  have hPrefixData (m : ℕ) (hm : m ≤ S.k) (c : LBond (S.truncate m)) :
      ‖((layerData (S.truncate m) U c * (layerData (S.truncate m) U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤
        α m := by
    by_cases hmk : m = S.k
    · subst m
      rw [show α S.k = α₁ by simp [α]]
      exact hFullData c
    · rw [show α m = α' by simp [α, hmk]]
      exact (hInteriorS.truncated m hm).2.2.2 c
  have hSizeA : ((S.L : ℝ) ^ S.mM + 1) * α₀ ≤ cₐ := by
    have h := (le_add_of_nonneg_right hα₁).trans hSize
    refine h.trans ((div_le_iff₀ hF).2 ?_)
    have h1 := mul_le_mul_of_nonneg_left (hW hOne) hcₐ.le
    rw [mul_one] at h1
    exact hηA.trans h1
  have hRegOn (m : ℕ) (hm : m ≤ S.k) (D : Set (Tor (ellT S.L S.mT))) :
      (S.truncate m).toDomSeq.RegWide G S.mM U₀ α₀
        (dirichletRegularSites (S.truncate m) D) := by
    intro j hj c s hs _
    exact hWide m hm j hj c s hs (fun _ _ => Set.mem_univ _)
  have hDomainAt (m : ℕ) : (S.truncate m).IsWide ΩD := by
    rcases hDomain with h | h
    · exact Or.inl h
    · right
      rintro z ⟨y, hy, hdist⟩
      apply h z
      refine ⟨y, ?_, hdist⟩
      by_cases hm : 1 ≤ m
      · rwa [truncate_Ω_of_le S hm] at hy
      · rw [truncate_Ω_of_lt S (Nat.lt_of_not_ge hm)] at hy
        exact hy.elim
  have hWideAt (m : ℕ) : WideDom (S.truncate m) ((S.truncate m).ef ⁻¹' ΩD) :=
    retainedFluctuation_wideDom_of_isWide (hDomainAt m)
  have hGridAt (m : ℕ) (hM : 12 ≤ (S.truncate m).L ^ (S.truncate m).mM)
      (hR' : 12 * (S.truncate m).L ≤ (S.truncate m).R) :
      GridDirichlet (S.truncate m) hM hR' ΩD := by
    exact hGrid hM hR'
  have hStepsAt (m : ℕ) (hm : m ≤ S.k) :=
    hSteps S hSL hmW hR hTor m hm (hSum m hm) hLog ΩD
      (hDomainAt m) (hWideAt m) (hGridAt m)
      U₀ α₀ hα₀ (hInteriorS.truncated m hm).1 (hRegOn m hm ΩD) hSizeA
  have hBase : RetainedLandauGaugeAt (S.truncate 0) hG ΩD U₀ U (α₀ + α 0) B₂ := by
    have hα := hα₁.trans (hαlow 0)
    have h := hInitial S ΩD U₀ U (α 0) (hWideAt 0)
      (hStepsAt 0 (Nat.zero_le _)).1 hU₀.1 hU.1 hα
      ((hαhigh 0).trans (hα'η.trans hη₀)) (hPrefixData 0 (Nat.zero_le _))
    have hBsize := mul_le_mul (le_max_right B (18 * Real.pi))
      (le_add_of_nonneg_left hα₀) hα hB₂
    exact RetainedLandauGaugeAt.mono hG h hBsize
  have hPrefixApriori (m : ℕ) (hm : m ≤ S.k) :
      RetainedLandauAprioriAt (S.truncate m) hG ΩD U₀ α₀ cₐ Cₐ B₂ := by
    intro A a₁ a₂ ha₁ ha₂ ha₁c ha₂c hA hMoved hGauge hVal hAvg hQuad
    have h := (hStepsAt m hm).2.1 A a₁ a₂ ha₁ ha₂ ha₁c ha₂c hA hMoved hGauge hVal hAvg hQuad
    exact h.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hα₀ ha₁))
  have hBudgets (m : ℕ) (_hm : m ≤ S.k) :=
    landau_induction_budgets hα₀ hα₁ (hα₁.trans (hαlow (m - 1))) (hαlow m) hK hB₂ hC
      (hαBound (m - 1)) (hαBound m)
      (by
        have hb : (max 1 (max B₂ (Cₐ * B₂)) * K) * ε ≤ η :=
          hSmall (by simp only [weights, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        exact (by simpa only [mul_assoc] using hb :
          max 1 (max B₂ (Cₐ * B₂)) * (K * ε) ≤ η).trans hηA)
      ((hSmall
        (by simp only [weights, D, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])).trans hη1)
  have hConstraint (m : ℕ) (hm : m ≤ S.k) :
      LandauInductionConstraint (S.truncate m) G U₀ U (α m) (Cₐ * (B₂ * (α₀ + α (m - 1)))) := by
    let T := S.truncate m
    let d := Cₐ * (B₂ * (α₀ + α (m - 1)))
    have hLT : (T.L : ℝ) = L := hSLr
    have hSeqT : hS T = h := hSeq
    have hRm₂ : 2 * T.L ≤ T.R * T.L ^ T.mM := (by omega : 2 * S.L ≤ 5 * S.L).trans hRm
    have hM₂ : 2 ≤ T.mM := hmW₂.trans hmW
    have hn := hn_of_mM T hM₂
    have hα₀ρ : (T.L : ℝ) ^ 2 * α₀ ≤ ρC := by
      rw [hLT]
      have h₁ := mul_le_mul_of_nonneg_left hα₀ε (sq_nonneg L)
      have h₂ : (2 * L ^ 2 + K) * ε ≤ η :=
        hSmall (by simp only [weights, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
      have h₃ := mul_nonneg (show 0 ≤ L ^ 2 + K by positivity) hε
      exact (by nlinarith only [h₁, h₂, h₃] : L ^ 2 * α₀ ≤ η).trans hηC
    have hd : 0 ≤ d := mul_nonneg hC (mul_nonneg hB₂ (add_nonneg hα₀ (hα₁.trans (hαlow _))))
    have hdε : d ≤ D * ε := by
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hαBound _) hB₂) hC).trans_eq
        (by dsimp only [D]; ring)
    have he : 4 * L * D * ε ≤ η :=
      hSmall (by simp only [weights, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
    have hdη : d ≤ η / (4 * L) := by
      refine hdε.trans ((le_div_iff₀ (show 0 < 4 * L by positivity)).2 ?_)
      nlinarith only [he]
    let t := η / (2 * L)
    have ht : 0 < t := div_pos hη (by positivity)
    have hdt : d < t := hdη.trans_lt (by
      dsimp only [t]
      apply div_lt_div_of_pos_left hη (by positivity)
      linarith)
    have htρ : (T.L : ℝ) * t ≤ ρC := by
      rw [hLT]
      have hEq : L * t = η / 2 := by dsimp only [t]; field_simp
      rw [hEq]
      linarith only [hη.le, hηC]
    have hLn : 1 ≤ L := by dsimp only [L]; exact_mod_cast R.Lpos
    have hdη' : d ≤ η := hdη.trans (div_le_self hη.le (by linarith))
    have hαR : d ≤ cR := hdη'.trans hηR
    have hSizeQ : (T.L : ℝ) ^ T.mM * α₀ ≤ c₀ := by
      have h := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hα₀).trans
        ((le_add_of_nonneg_right hα₁).trans hSize)
      exact h.trans ((div_le_iff₀ hF).2 (by
        have h1 := mul_le_mul_of_nonneg_left (hW hOne) hc₀.le
        rw [mul_one] at h1
        exact hηQ.trans h1))
    obtain ⟨hRowsT, hRem⟩ := hRows T hSeqT hR hn Set.univ (fun _ _ _ _ => Set.mem_univ _)
      U₀ α₀ hα₀ hU₀.1 (hRegOn m hm Set.univ) hSizeQ
    intro u A hu hA hAdm hMove hVal
    let W : Cfg[T] := (AverageHolo.moveC U₀ (aC T • A)).gauge u
    have hMoved : U.gauge (fun x => (u x)⁻¹) = AverageHolo.moveC U₀ (aC T • A) := hMove
    have hRestore : W = U := calc
      _ = (U.gauge (fun x => (u x)⁻¹)).gauge u :=
        congrArg (fun V : Cfg[T] => V.gauge u) hMoved.symm
      _ = U := by
        simpa only [inv_inv] using RelativeAverage.gauge_gauge_inv U (fun x => (u x)⁻¹)
    have hReal (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) :
        vectorBlockSpacing T x * ‖A μ x‖ < t := by
      simpa only [vectorBlockSpacing, sp, mul_comm] using
        (hVal (T.toDomSeq.sc x) (T.toDomSeq.sc_le x) μ x (T.ef_mem_sc x)).trans_lt hdt
    have hRegW : RegularField T hG W α₀ :=
      hRestore.symm ▸ (hInteriorS.truncated m hm).2.1
    have hAxW : InAxialGauge T .mean U₀ W :=
      hRestore.symm ▸ (hInteriorS.truncated m hm).2.2.1
    have hDataW (c : LBond T) :
        ‖((layerData T W c * (layerData T U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α m :=
      hRestore.symm ▸ hPrefixData m hm c
    have hLogBound (c : LBond T) : ‖(c.ac : ℂ) • relativeAverage T U₀ A c‖ < Real.log 2 := by
      have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
        exact_mod_cast hRm₂
      have hScaled := gauge_relative_average_scaled_bound T hRM hd hRowsT A hVal (hRem A d hd hαR hVal) c
      have hSquare : d ^ 2 ≤ d := by nlinarith only [mul_nonneg hd (sub_nonneg.mpr (hdη'.trans hη1))]
      have hBudget : 2 * (2 * L + C_R) * D * ε ≤ η :=
        hSmall (by simp only [weights, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
      calc
        _ ≤ 2 * (T.L : ℝ) * d + C_R * d ^ 2 := hScaled
        _ ≤ (2 * L + C_R) * d := by
          rw [hLT]
          nlinarith only [mul_le_mul_of_nonneg_left hSquare hCR]
        _ ≤ (2 * L + C_R) * (D * ε) := mul_le_mul_of_nonneg_left hdε (by positivity)
        _ ≤ η / 2 := by nlinarith only [hBudget]
        _ < Real.log 2 := by linarith only [hηLog, (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    have hRec := hRecover T hSeqT hn hRm₂ U₀ α₀ (α m) t hα₀ hα₀ρ
      (hα₀ε.trans (hεη.trans hηRep)) (hα₁.trans (hαlow m))
      ((hαhigh m).trans (hα'η.trans hηRep)) ht.le htρ (hInteriorS.truncated m hm).1
      A hReal hA u hu hAdm hRegW hAxW hDataW hLogBound
    refine ⟨hRec.1.trans (congrArg (fun V => constraintField T .mean (layerData T V) (layerData T U₀))
      hRestore), fun c => ?_⟩
    simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le] using hRec.2.1 c
  have hResult := retained_landau_induction_from_prefixes hG
    (AverageHolo.carrier_le_complexified G hGc hconn) ΩD U₀ U α₀ cₐ Cₐ B₂ α hC hBase
    (fun m hm => ⟨(hInteriorS.truncated m hm).2.1, (hInteriorS.truncated m hm).2.2.1⟩)
    hPrefixApriori (fun m hm => (hStepsAt m hm).2.2) hConstraint hBudgets
  simpa [α] using hResult

/-- The axial-to-Landau theorem with the torus as the Dirichlet domain. -/
theorem retained_landau_gauge_torus (R : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ mW : ℕ, ∃ r c₅ B₂ : ℝ, 0 < r ∧ 0 < c₅ ∧ 0 ≤ B₂ ∧
    ∀ S : SeqDom, S.L = R.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
      10 * S.L ^ S.mM < S.L ^ S.mT →
      (∀ m ≤ S.k, (S.truncate m).toContSeq.r1 (1 / 2) (r / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) →
      32 * Real.log S.L / r ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ (U₀ U : Cfg[S]) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
      RegularField S hG U₀ α₀ → RegularField S hG U α₀ →
      (∀ m ≤ S.k, (S.truncate m).toDomSeq.RegWide G S.mM U₀ α₀ Set.univ) →
      InAxialGauge S .mean U₀ U →
      (∀ c : LBond S, ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) →
      ((S.L : ℝ) ^ S.mM + 1) * α₀ + α₁ ≤ c₅ →
      RetainedLandauGaugeAt S hG Set.univ U₀ U (α₀ + α₁) B₂ := by
  obtain ⟨mW, r, c₅, B₂, hr, hc₅, hB₂, h⟩ := retained_landau_gauge_on_domain R G hG hGc hconn
  refine ⟨mW, r, c₅, B₂, hr, hc₅, hB₂, ?_⟩
  intro S hSL hmW hR hTor hSum hLog
  exact h S hSL hmW hR hTor hSum hLog Set.univ (Or.inl rfl) (fun _ _ => Or.inl rfl)

/-- The uniform axial-to-Landau theorem on the retained lattice. -/
theorem retained_landau_gauge (R : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ M₁ R₁ : ℕ, ∃ ϱb : ℝ, 0 < ϱb ∧ RetainedLandauGaugeTheorem hG R.L M₁ R₁ ϱb := by
  obtain ⟨mW, r, c₅, B₂, hr, hc₅, hB₂, h⟩ := retained_landau_gauge_on_domain R G hG hGc hconn
  let ϱb := max 1 (max (R.toContSeq.r1 (1 / 2) (r / 2)) (32 * Real.log R.L / r))
  have hϱb : 0 < ϱb := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R.L ^ mW, 21 * R.L, ϱb, hϱb, c₅, B₂, hc₅, hB₂, ?_⟩
  intro S hSL hm hR hϱ hTor ΩD hWide hGrid U₀ U α₀ α₁ hα₀ hα₁ hU₀ hU hReg hAx hData hSize
  have hmW : mW ≤ S.mM := by
    by_contra hn
    apply not_lt_of_ge hm
    rw [hSL]
    exact Nat.pow_lt_pow_right (by have := R.three_le_L; omega : 1 < R.L) (lt_of_not_ge hn)
  have hR' : 21 * S.L ≤ S.R := by rwa [hSL]
  have hSums (m : ℕ) (_hm : m ≤ S.k) :
      (S.truncate m).toContSeq.r1 (1 / 2) (r / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [r1_congr (S := S.truncate m) (S' := R) hSL]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hLog : 32 * Real.log S.L / r ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    calc
      _ = 32 * Real.log R.L / r := congrArg (fun l : ℕ => 32 * Real.log l / r) hSL
      _ ≤ ϱb := (le_max_right _ _).trans (le_max_right _ _)
      _ ≤ _ := hϱ
  exact h S hSL hmW hR' hTor hSums hLog ΩD hWide hGrid U₀ U α₀ α₁ hα₀.le hα₁ hU₀ hU
    hReg hAx hData hSize

end

end CoreLean.RetainedGauge
