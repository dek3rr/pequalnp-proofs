import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PEqualNP.Outside.L_lib_6644_aux

def code (x : Fin 6 → Bool) : Nat :=
  ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit ((1038651237 : Nat) + (2701515382 : Nat) * 4294967296) (code x)

abbrev cubeMatches (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)

def weightTwoPoints : Finset Nat := {0, 5, 9, 15, 29, 33, 44, 63}
def weightOnePoints : Finset Nat := {6, 19, 22, 23, 24, 26, 27, 34, 48, 50, 56}

def weight (x : Fin 6 → Bool) : Nat :=
  if code x ∈ weightTwoPoints then 2 else if code x ∈ weightOnePoints then 1 else 0

def cubeWeight (cube : Fin 6 → Fin 3) : Nat :=
  ∑ x : Fin 6 → Bool, if cubeMatches cube x then weight x else 0

lemma totalWeight : (∑ x : Fin 6 → Bool, weight x) = 27 := by
  decide +kernel

lemma positiveWeight_is_target : ∀ x : Fin 6 → Bool, weight x ≠ 0 → target x = true := by
  decide +kernel

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma validCubeWeight_le_two :
    ∀ cube : Fin 6 → Fin 3,
      (∀ x : Fin 6 → Bool, cubeMatches cube x → target x = true) →
      cubeWeight cube ≤ 2 := by
  decide +kernel

end PEqualNP.Outside.L_lib_6644_aux

theorem PEqualNP.Outside.L_lib_6644 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1038651237 : Nat) + (2701515382 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  classical
  intro h
  dsimp only at h
  rcases h with ⟨cover, hcard, hrep⟩
  have hvalid : ∀ cube ∈ cover,
      ∀ x : Fin 6 → Bool, PEqualNP.Outside.L_lib_6644_aux.cubeMatches cube x →
        PEqualNP.Outside.L_lib_6644_aux.target x = true := by
    intro cube hcube x hmatch
    have htarget := (hrep x).2 ⟨cube, hcube, hmatch⟩
    simpa [PEqualNP.Outside.L_lib_6644_aux.target,
      PEqualNP.Outside.L_lib_6644_aux.code] using htarget
  have hcubeBound : ∀ cube ∈ cover,
      PEqualNP.Outside.L_lib_6644_aux.cubeWeight cube ≤ 2 := by
    intro cube hcube
    apply PEqualNP.Outside.L_lib_6644_aux.validCubeWeight_le_two
    exact hvalid cube hcube
  have hpoint : ∀ x : Fin 6 → Bool,
      PEqualNP.Outside.L_lib_6644_aux.weight x ≤
        ∑ cube ∈ cover,
          if PEqualNP.Outside.L_lib_6644_aux.cubeMatches cube x then
            PEqualNP.Outside.L_lib_6644_aux.weight x else 0 := by
    intro x
    by_cases hw : PEqualNP.Outside.L_lib_6644_aux.weight x = 0
    · simp [hw]
    · have ht := PEqualNP.Outside.L_lib_6644_aux.positiveWeight_is_target x hw
      rcases (hrep x).mp (by simpa [PEqualNP.Outside.L_lib_6644_aux.target,
        PEqualNP.Outside.L_lib_6644_aux.code] using ht) with ⟨cube, hcube, hmatch⟩
      have hsingle : PEqualNP.Outside.L_lib_6644_aux.weight x =
          if PEqualNP.Outside.L_lib_6644_aux.cubeMatches cube x then
            PEqualNP.Outside.L_lib_6644_aux.weight x else 0 := by
        have hm : PEqualNP.Outside.L_lib_6644_aux.cubeMatches cube x := hmatch
        simp [hm]
      calc
        PEqualNP.Outside.L_lib_6644_aux.weight x =
            if PEqualNP.Outside.L_lib_6644_aux.cubeMatches cube x then
              PEqualNP.Outside.L_lib_6644_aux.weight x else 0 := hsingle
        _ ≤ ∑ d ∈ cover,
            if PEqualNP.Outside.L_lib_6644_aux.cubeMatches d x then
              PEqualNP.Outside.L_lib_6644_aux.weight x else 0 := by
          exact Finset.single_le_sum
            (f := fun d => if PEqualNP.Outside.L_lib_6644_aux.cubeMatches d x then
              PEqualNP.Outside.L_lib_6644_aux.weight x else 0)
            (fun d hd => Nat.zero_le _) hcube
  have htotal_le :
      (∑ x : Fin 6 → Bool, PEqualNP.Outside.L_lib_6644_aux.weight x) ≤
        ∑ x : Fin 6 → Bool, ∑ cube ∈ cover,
          if PEqualNP.Outside.L_lib_6644_aux.cubeMatches cube x then
            PEqualNP.Outside.L_lib_6644_aux.weight x else 0 := by
    apply Finset.sum_le_sum
    intro x hx
    exact hpoint x
  have hswap :
      (∑ x : Fin 6 → Bool, ∑ cube ∈ cover,
        if PEqualNP.Outside.L_lib_6644_aux.cubeMatches cube x then
          PEqualNP.Outside.L_lib_6644_aux.weight x else 0) =
      ∑ cube ∈ cover, PEqualNP.Outside.L_lib_6644_aux.cubeWeight cube := by
    simp only [PEqualNP.Outside.L_lib_6644_aux.cubeWeight]
    rw [Finset.sum_comm]
  have hbound :
      (∑ cube ∈ cover, PEqualNP.Outside.L_lib_6644_aux.cubeWeight cube) ≤
        2 * cover.card := by
    calc
      _ ≤ ∑ cube ∈ cover, 2 := by
        apply Finset.sum_le_sum
        intro cube hcube
        exact hcubeBound cube hcube
      _ = 2 * cover.card := by simp [Nat.mul_comm]
  rw [PEqualNP.Outside.L_lib_6644_aux.totalWeight] at htotal_le
  rw [hswap] at htotal_le
  have htotalBound : 27 ≤ 2 * cover.card := htotal_le.trans hbound
  have hcardBound : 2 * cover.card ≤ 26 := by
    simpa using Nat.mul_le_mul_left 2 hcard
  have hcontra : 27 ≤ 26 := htotalBound.trans hcardBound
  exact (Nat.not_succ_le_self 26) hcontra
