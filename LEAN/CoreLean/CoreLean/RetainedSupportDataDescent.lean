module

public import CoreLean.RetainedMinimalOrbitData
public import CoreLean.RetainedSupportCovariance

@[expose] public section

/-! The data plaquettes needed by the truncation descent on a support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- A wide region contains the five-spacing neighbourhood of its first domain. -/
theorem retained_support_wide_contains (S : SeqDom) {W : Set (Torus[S])} (hW : S.IsWide W)
    (x y : Torus[S]) (hy : y ∈ S.Ω 1) (hxy : dist x y ≤ 5 * sp S.L S.k 1) : x ∈ W := by
  rcases hW with h | h
  · rw [h]
    exact Set.mem_univ _
  · exact h x ⟨y, hy, hxy⟩

private theorem support_data_trunc_mem (S : SeqDom) {m j : ℕ} {x : Torus[S]}
    (hx : x ∈ (S.truncate m).Ω j) : x ∈ S.Ω j := by
  by_cases h : j ≤ m
  · rwa [S.truncate_Ω_of_le h] at hx
  · rw [S.truncate_Ω_of_lt (Nat.lt_of_not_ge h)] at hx
    exact False.elim hx

/-- Every positive-scale data plaquette of a truncation lies in a wide support. -/
theorem retained_support_positive_data_corners (S : SeqDom) {W : Set (Torus[S])} (hW : S.IsWide W)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) {m l : ℕ} (hl : 1 ≤ l) (i k : Fin 4) (x : Level[S, l])
    (hp : IsDataPlaquette (S.truncate m) l i k x) :
    ∀ a b, levelPoint S l (dataCorner S l i k x a b) ∈ W := by
  obtain ⟨a₀, b₀, hy⟩ := hp.2.2.1
  let y := levelPoint S l (dataCorner S l i k x a₀ b₀)
  have hY : y ∈ S.Ω l := support_data_trunc_mem S hy
  intro a b
  let z := levelPoint S l (dataCorner S l i k x a b)
  have hDist : dist z y ≤ sp S.L S.k l := dist_dataCorners_le S hp.1 hp.2.1 x a b a₀ b₀
  rcases hl.eq_or_lt with hl | hl
  · have he : l = 1 := hl.symm
    rw [he] at hY hDist
    exact retained_support_wide_contains S hW z y hY (hDist.trans
      (le_mul_of_one_le_left (Lattices.sp_pos S.Lpos _).le (by norm_num)))
  · have hClose : dist z y < 5 * sp S.L S.k l := by linarith only [hDist, Lattices.sp_pos (k := S.k) S.Lpos l]
    have hIn := S.layer_bonds_i (c := 5) (by exact_mod_cast hRM) hp.1 hY hClose
    have h₁ : z ∈ S.Ω 1 := S.Ω_anti (by omega : 1 ≤ l - 1) hIn
    exact retained_support_wide_contains S hW z z h₁ (by rw [dist_self]; positivity [Lattices.sp_pos (k := S.k) S.Lpos 1])

/-- The scale-zero plaquettes read at a removed layer boundary lie in
the same support as the positive-scale data plaquettes. -/
theorem retained_support_boundary_data_corners (S : SeqDom) {W : Set (Torus[S])} (hW : S.IsWide W)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) {m t l : ℕ} (ht : 1 ≤ t) (htk : t ≤ S.k)
    (i k : Fin 4) (x : Level[S, l]) (hp : IsDataPlaquette (S.truncate m) l i k x)
    (hNear : ∃ a b, levelPoint S l (dataCorner S l i k x a b) ∈ dataExtensionBoundary S t) :
    ∀ a b, levelPoint S l (dataCorner S l i k x a b) ∈ W := by
  by_cases hl : 1 ≤ l
  · exact retained_support_positive_data_corners S hW hRM hl i k x hp
  obtain ⟨a₀, b₀, hB⟩ := hNear
  let p := levelPoint S l (dataCorner S l i k x a₀ b₀)
  obtain ⟨y, hy, hDist⟩ := hB.1
  intro a b
  let z := levelPoint S l (dataCorner S l i k x a b)
  have hCorner : dist z p ≤ sp S.L S.k 0 := by
    have h := dist_dataCorners_le S hp.1 hp.2.1 x a b a₀ b₀
    exact h.trans_eq (congrArg (sp S.L S.k) (show l = 0 by omega))
  have hSum : dist z y ≤ sp S.L S.k 0 + 4 * sp S.L S.k t :=
    (dist_triangle z p y).trans (add_le_add hCorner hDist)
  rcases ht.eq_or_lt with ht | ht
  · have he : t = 1 := ht.symm
    rw [he] at hy hSum
    exact retained_support_wide_contains S hW z y hy (hSum.trans (by linarith only [S.sp_mono (by decide : 0 ≤ 1)]))
  · have hClose : dist z y < 5 * sp S.L S.k t := by
      linarith only [hSum, S.sp_ge_three t ht.le, Lattices.sp_pos (k := S.k) S.Lpos 0]
    have hIn := S.layer_bonds_i (c := 5) (by exact_mod_cast hRM) htk hy hClose
    have h₁ : z ∈ S.Ω 1 := S.Ω_anti (by omega : 1 ≤ t - 1) hIn
    exact retained_support_wide_contains S hW z z h₁ (by rw [dist_self]; positivity [Lattices.sp_pos (k := S.k) S.Lpos 1])

/-- Regularity on the support suffices for each boundary plaquette read
in the descending family of prescribed data. -/
theorem retained_support_prefix_boundary_regular (S : SeqDom) {W : Set (Torus[S])} (hW : S.IsWide W)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (m : ℕ) (hm : m ≤ S.k)
    (V : LBond (S.truncate m) → Matˣ) {ε : ℝ}
    (hReg : SupportedRegularData (S.truncate m) (S.ef ⁻¹' W) V ε) : PrefixBoundaryRegular S m V ε := by
  intro t ht htm l i k x hp hBoundary
  refine hReg l i k x hp fun a b => ?_
  let z := dataCorner (S.truncate m) l i k x a b
  let z₀ := SFCov.ups (hS S) S.mT S.k l z
  have he : S.ef z₀ = levelPoint S l z := levelPoint_ups S hp.1 z
  have hz := retained_support_boundary_data_corners S hW hRM ht (htm.trans hm) i k x hp hBoundary a b
  exact ⟨z₀, (by change S.ef z₀ ∈ W; rw [he]; exact hz), he⟩

/-- Prescribed data on all prefixes of the supported minimiser induction. -/
structure SupportedMinimalOrbitDataFamily (G : GaugeGroup N) (S : SeqDom) (W : Set (Torus[S]))
    (m : ℕ) (V : LBond (S.truncate m) → Matˣ) (εOuter ε C₁ : ℝ) where
  data : ∀ l : ℕ, LBond (S.truncate l) → Matˣ
  terminal : data m = V
  group : ∀ l ≤ m, ∀ c, data l c ∈ G.carrier
  regular : ∀ l ≤ m, RegularDataOn (S.truncate l) W (data l) εOuter
  boundary : ∀ l ≤ m, PrefixBoundaryRegular S l (data l) ε
  descent : ∀ j < m, MinimalOrbitDataDescent G S j (data (j + 1)) (data j) C₁ ε

private def supportedOrbit_initialData (G : GaugeGroup N) (S : SeqDom) (W : Set (Torus[S]))
    (V : LBond (S.truncate 0) → Matˣ) {εOuter ε C₁ : ℝ} (hV : ∀ c, V c ∈ G.carrier)
    (hReg : RegularDataOn (S.truncate 0) W V εOuter) (hBoundary : PrefixBoundaryRegular S 0 V ε) :
    SupportedMinimalOrbitDataFamily G S W 0 V εOuter ε C₁ := by
  let data (l : ℕ) : LBond (S.truncate l) → Matˣ :=
    if he : l = 0 then Eq.ndrec (motive := fun m => LBond (S.truncate m) → Matˣ) V he.symm
    else fun _ => 1
  have hZero : data 0 = V := by simp only [data, dite_eq_left rfl]
  refine ⟨data, hZero, ?_, ?_, ?_, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  · intro l hl
    have he : l = 0 := Nat.eq_zero_of_le_zero hl
    subst l
    rwa [hZero]
  · intro l hl
    have he : l = 0 := Nat.eq_zero_of_le_zero hl
    subst l
    rwa [hZero]
  · intro l hl
    have he : l = 0 := Nat.eq_zero_of_le_zero hl
    subst l
    rwa [hZero]

private def supportedOrbit_extendData (G : GaugeGroup N) (S : SeqDom) (W : Set (Torus[S])) (j : ℕ)
    (V : LBond (S.truncate (j + 1)) → Matˣ) (V' : LBond (S.truncate j) → Matˣ)
    {εOuter ε C₁ : ℝ} (F : SupportedMinimalOrbitDataFamily G S W j V' εOuter ε C₁)
    (hV : ∀ c, V c ∈ G.carrier) (hReg : RegularDataOn (S.truncate (j + 1)) W V εOuter)
    (hBoundary : PrefixBoundaryRegular S (j + 1) V ε)
    (hStep : MinimalOrbitDataDescent G S j V V' C₁ ε) :
    SupportedMinimalOrbitDataFamily G S W (j + 1) V εOuter ε C₁ := by
  let data (l : ℕ) : LBond (S.truncate l) → Matˣ :=
    if he : l = j + 1 then Eq.ndrec (motive := fun m => LBond (S.truncate m) → Matˣ) V he.symm
    else F.data l
  have hTop : data (j + 1) = V := by simp only [data, dite_eq_left rfl]
  have hBelow (l : ℕ) (hl : l ≤ j) : data l = F.data l := by
    by_cases he : l = j + 1
    · omega
    · simp only [data, dite_eq_right he]
  refine ⟨data, hTop, ?_, ?_, ?_, ?_⟩
  · intro l hl
    rcases hl.lt_or_eq with hlt | rfl
    · rw [hBelow l (Nat.le_of_lt_succ hlt)]
      exact F.group l (Nat.le_of_lt_succ hlt)
    · rwa [hTop]
  · intro l hl
    rcases hl.lt_or_eq with hlt | rfl
    · rw [hBelow l (Nat.le_of_lt_succ hlt)]
      exact F.regular l (Nat.le_of_lt_succ hlt)
    · rwa [hTop]
  · intro l hl
    rcases hl.lt_or_eq with hlt | rfl
    · rw [hBelow l (Nat.le_of_lt_succ hlt)]
      exact F.boundary l (Nat.le_of_lt_succ hlt)
    · rwa [hTop]
  · intro l hl
    rcases (Nat.le_of_lt_succ hl).lt_or_eq with hlt | he
    · rw [hBelow (l + 1) (Nat.succ_le_of_lt hlt), hBelow l hlt.le]
      exact F.descent l hlt
    · subst l
      rw [hTop, hBelow j le_rfl, F.terminal]
      exact hStep

/-- The descending data family exists with one tolerance on the support
and one tolerance for its successive layer boundaries. -/
theorem retained_support_minimal_orbit_data_family (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ cEx CB C₁ : ℝ, 0 < cEx ∧ 1 ≤ CB ∧ 0 < C₁ ∧
      ∀ (S : SeqDom), S.L = L → 5 * S.L ≤ S.R * S.L ^ S.mM → ∀ W : Set (Torus[S]), S.IsWide W →
      ∀ (V : LBond (S.truncate S.k) → Matˣ), (∀ c, V c ∈ G.carrier) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ cEx → RegularDataOn (S.truncate S.k) W V ε →
      Nonempty (SupportedMinimalOrbitDataFamily G S W S.k V (CB * ε) ε C₁) := by
  obtain ⟨cEx, Cax, C3, hc, hCax, hC3, hExtend⟩ := retained_data_extension_on G hGc L hL
  let CB := 1 + 4 * Cax * (L : ℝ)^2
  let C₁ := 4 * (L : ℝ) * C3 * Cax * (L : ℝ)^2
  have hL₀ : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCB : 1 ≤ CB := le_add_of_nonneg_right (by positivity)
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨cEx, CB, C₁, hc, hCB, hC₁, ?_⟩
  intro S hSL hRM W hWide V hV ε hε hεc hReg
  let εOuter := CB * ε
  have hεOuter : ε ≤ εOuter := le_mul_of_one_le_left hε hCB
  have hRM₄ : 4 * S.L ≤ S.R * S.L ^ S.mM := (by omega : 4 * S.L ≤ 5 * S.L).trans hRM
  have hDown : ∀ m ≤ S.k, ∀ Z : LBond (S.truncate m) → Matˣ, (∀ c, Z c ∈ G.carrier) →
      RegularDataOn (S.truncate m) W Z εOuter → PrefixBoundaryRegular S m Z ε →
      Nonempty (SupportedMinimalOrbitDataFamily G S W m Z εOuter ε C₁) := by
    intro m
    induction m with
    | zero =>
      intro _ Z hZ hR hB
      exact ⟨supportedOrbit_initialData G S W Z hZ hR hB⟩
    | succ j ih =>
      intro hj Z hZ hR hB
      have hjk : j < S.k := Nat.lt_of_succ_le hj
      obtain ⟨u, Z', hu, hZ', _, _, hKeep, _, hRegZ', hCov, hAvg⟩ := hExtend S hSL hRM₄ j hjk W
        (fun i k x hp => retained_support_positive_data_corners S hWide hRM (Nat.succ_pos _) i k x hp)
        Z hZ εOuter ε hε (le_min hεOuter hεc) hR (hB _ (by omega) le_rfl)
      have hRegW : RegularDataOn (S.truncate j) W Z' εOuter := by
        change RegularDataOn (S.truncate j) W Z' (max εOuter εOuter) at hRegZ'
        rwa [max_self] at hRegZ'
      have hBoundW := minimalOrbit_prefixBoundaryRegular_of_exterior S hjk hRM₄ Z Z' u hu hB hCov
      obtain ⟨F⟩ := ih hjk.le Z' hZ' hRegW hBoundW
      have hStep : MinimalOrbitDataDescent G S j Z Z' C₁ ε := ⟨u, hu, hKeep, hAvg⟩
      exact ⟨supportedOrbit_extendData G S W j Z Z' F hZ hR hB hStep⟩
  exact hDown S.k le_rfl V hV (fun l i k x hp hW => (hReg l i k x hp hW).trans hεOuter)
    (fun t ht htk l i k x hp hNear => hReg l i k x hp
      (retained_support_boundary_data_corners S hWide hRM ht htk i k x hp hNear))

end

end CoreLean.RetainedVariational
