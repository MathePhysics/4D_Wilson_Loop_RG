module

public import CoreLean.GridCubes

@[expose] public section

/-! # `def:grid-maps`(ii): the image of a walk

For a walk `ω` of the first setting with `X(ω) ⊆ X` and cubes of levels at most `n + 1`, `τω` is the sequence of the
image cubes with the same radii (`GridMap.walkMap`); consecutive enlarged cubes intersect because `τ` carries the
enlarged cubes (`mem_enl_map`), the reference and corner sites of every cube lying in `□̃⁰ ⊆ X(ω)`. That the image cubes
are cubes of the second setting is the first step of the proof of `lem:walk-locality`, here a hypothesis.
* `ciSite_mem_enl`, `refSite_mem_enl`, `GridMap.walkMap`, `GridMap.walkMap_cubes`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal

variable {n : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}

/-- The site below the corner lies in every enlarged cube. -/
lemma ciSite_mem_enl (q : (WalkBridge.toScales T hM hR).Idx) (r : ℕ) : ciSite q ∈ enl q r := by
  rw [mem_enl_iff_vma]
  intro ν
  rw [sub_self, ZMod.valMinAbs_zero]
  have : (1 : ℤ) ≤ ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ T.Lpos
  have h1 : (1 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := by push_cast; omega
  constructor <;> nlinarith

/-- The reference site lies in every enlarged cube. -/
lemma refSite_mem_enl (q : (WalkBridge.toScales T hM hR).Idx) (r : ℕ) :
    refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ∈ enl q r := by
  rw [mem_enl_iff_vma]
  intro ν
  have hhalf : 2 * Blocks.half T.L (T.mM + (q.1 : ℕ)) + 1 = T.L ^ (T.mM + (q.1 : ℕ)) :=
    Blocks.two_half_add_one T.L_odd _
  have hi : (q.1 : ℕ) ≤ T.k := Nat.lt_succ_iff.1 q.1.2
  have hmT : T.mM ≤ T.mT := T.mM_le
  have hNbig : T.L ^ (T.mM + (q.1 : ℕ)) < SequenceAverages.N0 T := by
    rw [SequenceAverages.N0_eq]
    have := Nat.pow_le_pow_right T.Lpos (show T.mM + (q.1 : ℕ) ≤ T.mT + T.k by omega)
    omega
  have e : refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ν - ciSite q ν =
      ((-((Blocks.half T.L (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) : ℤ) : ZMod (SequenceAverages.N0 T)) := by
    rw [ciSite_eq]; push_cast; ring
  rw [e, Blocks.valMinAbs_intCast (by omega) (by omega)]
  have h1 : (1 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := by push_cast; omega
  have hp : (0 : ℤ) ≤ ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
  constructor <;> push_cast at hhalf ⊢ <;> nlinarith

variable {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}

/-- **The image of a walk** (see the module documentation). -/
def GridMap.walkMap (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    {hD : GridDirichlet T hM hR ΩD} (hD' : GridDirichlet T' hM' hR' ΩD') (ω : RWalk hD RW)
    (hlev : ∀ c ∈ ω.cubes, (c.1.1 : ℕ) ≤ n + 1) (hXω : ω.X ⊆ X)
    (hInD : ∀ c ∈ ω.cubes, (toDomainsDirichlet T' hM' hR' hD').InD (τ.cubeMap (hM' := hM') (hR' := hR') hk c.1)) :
    RWalk hD' RW where
  cubes := ω.cubes.map fun c => (τ.cubeMap (hM' := hM') (hR' := hR') hk c.1, c.2)
  ne := by simpa using ω.ne
  mem := by
    intro c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    exact ⟨hInD c0 hc0, (ω.mem c0 hc0).2⟩
  chain := by
    -- the sites of the cubes of the walk lie in `X`
    have hin : ∀ c ∈ ω.cubes, ∀ r ≤ c.2 + 9, ∀ x ∈ enl c.1 r, x ∈ X := fun c hc r hr x hx =>
      hXω (show x ∈ ⋃ c ∈ ω.cubes, enl c.1 (c.2 + 9) from Set.mem_iUnion₂.2 ⟨c, hc, enl_mono c.1 hr hx⟩)
    have href : ∀ c ∈ ω.cubes, refSite (N := SequenceAverages.N0 T) T.L T.mM c.1.1 c.1.2 ∈ X := fun c hc =>
      hin c hc 0 (Nat.zero_le _) _ (refSite_mem_enl c.1 0)
    have hci : ∀ c ∈ ω.cubes, ciSite c.1 ∈ X := fun c hc => hin c hc 0 (Nat.zero_le _) _ (ciSite_mem_enl c.1 0)
    refine (List.isChain_map _).2 (List.IsChain.imp_of_mem_imp (fun a b ha hb h => ?_) ω.chain)
    obtain ⟨z, hza, hzb⟩ := h
    have hzX : z ∈ X := hin a ha (a.2 + 4) (by omega) z hza
    exact ⟨τ.map z, (τ.mem_enl_map hk hL hmM a.1 (hlev a ha) (href a ha) (hci a ha) _ hzX).1 hza,
      (τ.mem_enl_map hk hL hmM b.1 (hlev b hb) (href b hb) (hci b hb) _ hzX).1 hzb⟩

/-- **The image of an enlarged cube is the enlarged cube of the image**: for a cube of level at most `n + 1` with
`□̃^r ⊆ X`, small compared with the torus, every point of `(τ□)̃^r` is the image of a point of `□̃^r`. -/
theorem GridMap.enl_image' (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hq : (q.1 : ℕ) ≤ n + 1) (r : ℕ) (hsub : enl q r ⊆ X)
    (hsmall : 2 * (r + 1) * T.L ^ (T.mM + (q.1 : ℕ)) ≤ SequenceAverages.N0 T)
    {y : Site (SequenceAverages.N0 T')} (hy : y ∈ enl (τ.cubeMap (hM' := hM') (hR' := hR') hk q) r) :
    ∃ x ∈ enl q r, τ.map x = y := by
  have href := hsub (refSite_mem_enl q r)
  have hci := hsub (ciSite_mem_enl q r)
  rw [mem_enl_iff_vma, τ.ciSite_cubeMap hk hL hmM q hq href hci] at hy
  have hlev : ((τ.cubeMap (hM' := hM') (hR' := hR') hk q).1 : ℕ) = q.1 := rfl
  rw [hlev, hL, hmM] at hy
  set t : Fin 4 → ℤ := fun ν => (y ν - τ.map (ciSite q) ν).valMinAbs with ht
  set x : Site (SequenceAverages.N0 T) := fun ν => ciSite q ν + ((t (τ.σ ν) : ℤ) : ZMod (SequenceAverages.N0 T)) with hxdef
  have hP : (0 : ℤ) ≤ ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
  have hsm : (2 : ℤ) * ((r + 1 : ℕ) : ℤ) * ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) ≤ (SequenceAverages.N0 T : ℤ) := by
    exact_mod_cast hsmall
  have hvx : ∀ ν, (x ν - ciSite q ν).valMinAbs = t (τ.σ ν) := fun ν => by
    have e : x ν - ciSite q ν = ((t (τ.σ ν) : ℤ) : ZMod (SequenceAverages.N0 T)) := by
      simp only [hxdef]; ring
    rw [e]
    obtain ⟨h1, h2⟩ := hy (τ.σ ν)
    exact Blocks.valMinAbs_intCast (by nlinarith) (by nlinarith)
  have hxq : x ∈ enl q r := by
    rw [mem_enl_iff_vma]
    intro ν
    rw [hvx ν]
    exact hy (τ.σ ν)
  refine ⟨x, hxq, funext fun ν' => ?_⟩
  obtain ⟨ν, rfl⟩ := τ.σ.surjective ν'
  have h := τ.valMinAbs_sub (hsub hxq) hci ν
  rw [hvx ν] at h
  have e : τ.map x (τ.σ ν) - τ.map (ciSite q) (τ.σ ν) = y (τ.σ ν) - τ.map (ciSite q) (τ.σ ν) := by
    rw [← ZMod.coe_valMinAbs (τ.map x (τ.σ ν) - τ.map (ciSite q) (τ.σ ν)), h, ← ZMod.coe_valMinAbs (y (τ.σ ν) - _)]
  exact sub_left_injective e

/-- `GridMap.enl_image'` under `4(r + 1)L^{M+j} ≤ N₀`. -/
theorem GridMap.enl_image (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hq : (q.1 : ℕ) ≤ n + 1) (r : ℕ) (hsub : enl q r ⊆ X)
    (hsmall : 4 * (r + 1) * T.L ^ (T.mM + (q.1 : ℕ)) ≤ SequenceAverages.N0 T)
    {y : Site (SequenceAverages.N0 T')} (hy : y ∈ enl (τ.cubeMap (hM' := hM') (hR' := hR') hk q) r) :
    ∃ x ∈ enl q r, τ.map x = y :=
  τ.enl_image' hk hL hmM q hq r hsub ((Nat.mul_le_mul_right _ (by omega)).trans hsmall) hy

/-- **`X(τω) = τ(X(ω))`**. -/
theorem GridMap.walkMap_X (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    {hD : GridDirichlet T hM hR ΩD} (hD' : GridDirichlet T' hM' hR' ΩD') (ω : RWalk hD RW)
    (hlev : ∀ c ∈ ω.cubes, (c.1.1 : ℕ) ≤ n + 1) (hXω : ω.X ⊆ X)
    (hInD : ∀ c ∈ ω.cubes, (toDomainsDirichlet T' hM' hR' hD').InD (τ.cubeMap (hM' := hM') (hR' := hR') hk c.1))
    (hsmall : ∀ c ∈ ω.cubes, 4 * (c.2 + 9 + 1) * T.L ^ (T.mM + (c.1.1 : ℕ)) ≤ SequenceAverages.N0 T)
    (y : Site (SequenceAverages.N0 T')) :
    y ∈ (τ.walkMap hk hL hmM hD' ω hlev hXω hInD).X ↔ ∃ x ∈ ω.X, τ.map x = y := by
  have hsubc : ∀ c ∈ ω.cubes, enl c.1 (c.2 + 9) ⊆ X := fun c hc x hx =>
    hXω (show x ∈ ⋃ c ∈ ω.cubes, enl c.1 (c.2 + 9) from Set.mem_iUnion₂.2 ⟨c, hc, hx⟩)
  constructor
  · intro hy
    obtain ⟨c', hc', hyc⟩ := Set.mem_iUnion₂.1 hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨x, hx, hxy⟩ := τ.enl_image hk hL hmM c.1 (hlev c hc) (c.2 + 9) (hsubc c hc) (hsmall c hc) hyc
    exact ⟨x, Set.mem_iUnion₂.2 ⟨c, hc, hx⟩, hxy⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    refine Set.mem_iUnion₂.2 ⟨(τ.cubeMap (hM' := hM') (hR' := hR') hk c.1, c.2), List.mem_map.2 ⟨c, hc, rfl⟩, ?_⟩
    exact (τ.mem_enl_map hk hL hmM c.1 (hlev c hc) (hsubc c hc (refSite_mem_enl c.1 _))
      (hsubc c hc (ciSite_mem_enl c.1 _)) _ (hXω hx)).1 hxc

end GridMaps
end CoreLean
