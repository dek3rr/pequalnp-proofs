import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137465

private theorem ex1 (P : Fin 1 → Prop) : (∃ x, P x) ↔ P 0 := by
  constructor
  · rintro ⟨x, hx⟩
    fin_cases x <;> tauto
  · intro hx
    exact ⟨0, hx⟩

private theorem ex2 (P : Fin 2 → Prop) : (∃ x, P x) ↔ P 0 ∨ P 1 := by
  constructor
  · rintro ⟨x, hx⟩
    fin_cases x <;> tauto
  · intro hx
    rcases hx with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem ex3 (P : Fin 3 → Prop) : (∃ x, P x) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨x, hx⟩
    fin_cases x <;> tauto
  · intro hx
    rcases hx with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

private theorem ex8 (P : Fin 8 → Prop) : (∃ x, P x) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 ∨ P 6 ∨ P 7 := by
  constructor
  · rintro ⟨x, hx⟩
    fin_cases x <;> tauto
  · intro hx
    rcases hx with h | h | h | h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩
    · exact ⟨7, h⟩

open Std.Tactic.BVDecide
private def bit (i : Nat) : BoolExpr Nat := .literal i

private def sample0 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 0) (bit 1)) (.gate .or (bit 2) (bit 3)))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 4) (.gate .or (bit 5) (.gate .and (bit 6) v0))) (.gate .or (bit 7) (.gate .or (bit 8) (.gate .and (bit 9) v0))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 10) (.gate .or (bit 11) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1)))) (.gate .or (bit 14) (.gate .or (bit 15) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1)))))
  (.gate .or (bit 18) (.gate .or (bit 19) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2)))))
private def sample1 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 23) (bit 24)) (.gate .or (bit 25) (bit 26)))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 27) (.gate .or (bit 28) (.gate .and (bit 6) v0))) (.gate .or (bit 29) (.gate .or (bit 30) (.gate .and (bit 9) v0))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 31) (.gate .or (bit 32) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1)))) (.gate .or (bit 33) (.gate .or (bit 34) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1)))))
  (.gate .or (bit 35) (.gate .or (bit 36) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2)))))
private def sample2 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 37) (bit 24)) (.gate .or (bit 38) (bit 26)))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 39) (.gate .or (bit 28) (.gate .and (bit 6) v0))) (.gate .or (bit 40) (.gate .or (bit 30) (.gate .and (bit 9) v0))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 41) (.gate .or (bit 32) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1)))) (.gate .or (bit 42) (.gate .or (bit 34) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1)))))
  (.gate .or (bit 43) (.gate .or (bit 36) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2)))))
private def sample3 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 1) (bit 24)) (.gate .or (bit 3) (bit 26)))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 5) (.gate .or (bit 28) (.gate .and (bit 6) v0))) (.gate .or (bit 8) (.gate .or (bit 30) (.gate .and (bit 9) v0))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 11) (.gate .or (bit 32) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1)))) (.gate .or (bit 15) (.gate .or (bit 34) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1)))))
  (.gate .or (bit 19) (.gate .or (bit 36) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2)))))
private def sample4 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 23) (.gate .or (bit 44) (bit 45))) (.gate .or (bit 25) (.gate .or (bit 46) (bit 47))))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 27) (.gate .or (bit 48) (.gate .or (bit 49) (.gate .and (bit 6) v0)))) (.gate .or (bit 29) (.gate .or (bit 50) (.gate .or (bit 51) (.gate .and (bit 9) v0)))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 31) (.gate .or (bit 52) (.gate .or (bit 53) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1))))) (.gate .or (bit 33) (.gate .or (bit 54) (.gate .or (bit 55) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1))))))
  (.gate .or (bit 35) (.gate .or (bit 56) (.gate .or (bit 57) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2))))))
private def sample5 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 23) (.gate .or (bit 44) (bit 58))) (.gate .or (bit 25) (.gate .or (bit 46) (bit 59))))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 27) (.gate .or (bit 48) (.gate .or (bit 60) (.gate .and (bit 6) v0)))) (.gate .or (bit 29) (.gate .or (bit 50) (.gate .or (bit 61) (.gate .and (bit 9) v0)))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 31) (.gate .or (bit 52) (.gate .or (bit 62) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1))))) (.gate .or (bit 33) (.gate .or (bit 54) (.gate .or (bit 63) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1))))))
  (.gate .or (bit 35) (.gate .or (bit 56) (.gate .or (bit 64) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2))))))
private def sample6 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 1) (bit 58)) (.gate .or (bit 3) (bit 59)))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 5) (.gate .or (bit 60) (.gate .and (bit 6) v0))) (.gate .or (bit 8) (.gate .or (bit 61) (.gate .and (bit 9) v0))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 11) (.gate .or (bit 62) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1)))) (.gate .or (bit 15) (.gate .or (bit 63) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1)))))
  (.gate .or (bit 19) (.gate .or (bit 64) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2)))))
private def sample7 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 23) (.gate .or (bit 37) (bit 24))) (.gate .or (bit 25) (.gate .or (bit 38) (bit 26))))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 27) (.gate .or (bit 39) (.gate .or (bit 28) (.gate .and (bit 6) v0)))) (.gate .or (bit 29) (.gate .or (bit 40) (.gate .or (bit 30) (.gate .and (bit 9) v0)))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 31) (.gate .or (bit 41) (.gate .or (bit 32) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1))))) (.gate .or (bit 33) (.gate .or (bit 42) (.gate .or (bit 34) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1))))))
  (.gate .or (bit 35) (.gate .or (bit 43) (.gate .or (bit 36) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2))))))
private def sample8 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 0) (.gate .or (bit 1) (bit 24))) (.gate .or (bit 2) (.gate .or (bit 3) (bit 26))))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 4) (.gate .or (bit 5) (.gate .or (bit 28) (.gate .and (bit 6) v0)))) (.gate .or (bit 7) (.gate .or (bit 8) (.gate .or (bit 30) (.gate .and (bit 9) v0)))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 10) (.gate .or (bit 11) (.gate .or (bit 32) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1))))) (.gate .or (bit 14) (.gate .or (bit 15) (.gate .or (bit 34) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1))))))
  (.gate .or (bit 18) (.gate .or (bit 19) (.gate .or (bit 36) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2))))))
private def sample9 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 37) (.gate .or (bit 1) (bit 24))) (.gate .or (bit 38) (.gate .or (bit 3) (bit 26))))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 39) (.gate .or (bit 5) (.gate .or (bit 28) (.gate .and (bit 6) v0)))) (.gate .or (bit 40) (.gate .or (bit 8) (.gate .or (bit 30) (.gate .and (bit 9) v0)))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 41) (.gate .or (bit 11) (.gate .or (bit 32) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1))))) (.gate .or (bit 42) (.gate .or (bit 15) (.gate .or (bit 34) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1))))))
  (.gate .or (bit 43) (.gate .or (bit 19) (.gate .or (bit 36) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2))))))
private def sample10 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 23) (.gate .or (bit 44) (.gate .or (bit 1) (bit 45)))) (.gate .or (bit 25) (.gate .or (bit 46) (.gate .or (bit 3) (bit 47)))))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 27) (.gate .or (bit 48) (.gate .or (bit 5) (.gate .or (bit 49) (.gate .and (bit 6) v0))))) (.gate .or (bit 29) (.gate .or (bit 50) (.gate .or (bit 8) (.gate .or (bit 51) (.gate .and (bit 9) v0))))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 31) (.gate .or (bit 52) (.gate .or (bit 11) (.gate .or (bit 53) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1)))))) (.gate .or (bit 33) (.gate .or (bit 54) (.gate .or (bit 15) (.gate .or (bit 55) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1)))))))
  (.gate .or (bit 35) (.gate .or (bit 56) (.gate .or (bit 19) (.gate .or (bit 57) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2)))))))
private def sample11 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 23) (.gate .or (bit 44) (.gate .or (bit 24) (bit 45)))) (.gate .or (bit 25) (.gate .or (bit 46) (.gate .or (bit 26) (bit 47)))))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 27) (.gate .or (bit 48) (.gate .or (bit 28) (.gate .or (bit 49) (.gate .and (bit 6) v0))))) (.gate .or (bit 29) (.gate .or (bit 50) (.gate .or (bit 30) (.gate .or (bit 51) (.gate .and (bit 9) v0))))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 31) (.gate .or (bit 52) (.gate .or (bit 32) (.gate .or (bit 53) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1)))))) (.gate .or (bit 33) (.gate .or (bit 54) (.gate .or (bit 34) (.gate .or (bit 55) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1)))))))
  (.gate .or (bit 35) (.gate .or (bit 56) (.gate .or (bit 36) (.gate .or (bit 57) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2)))))))
private def sample12 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 23) (.gate .or (bit 1) (bit 58))) (.gate .or (bit 25) (.gate .or (bit 3) (bit 59))))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 27) (.gate .or (bit 5) (.gate .or (bit 60) (.gate .and (bit 6) v0)))) (.gate .or (bit 29) (.gate .or (bit 8) (.gate .or (bit 61) (.gate .and (bit 9) v0)))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 31) (.gate .or (bit 11) (.gate .or (bit 62) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1))))) (.gate .or (bit 33) (.gate .or (bit 15) (.gate .or (bit 63) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1))))))
  (.gate .or (bit 35) (.gate .or (bit 19) (.gate .or (bit 64) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2))))))
private def sample13 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 0) (.gate .or (bit 1) (bit 58))) (.gate .or (bit 2) (.gate .or (bit 3) (bit 59))))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 4) (.gate .or (bit 5) (.gate .or (bit 60) (.gate .and (bit 6) v0)))) (.gate .or (bit 7) (.gate .or (bit 8) (.gate .or (bit 61) (.gate .and (bit 9) v0)))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 10) (.gate .or (bit 11) (.gate .or (bit 62) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1))))) (.gate .or (bit 14) (.gate .or (bit 15) (.gate .or (bit 63) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1))))))
  (.gate .or (bit 18) (.gate .or (bit 19) (.gate .or (bit 64) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2))))))
private def sample14 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 23) (.gate .or (bit 44) (.gate .or (bit 24) (bit 58)))) (.gate .or (bit 25) (.gate .or (bit 46) (.gate .or (bit 26) (bit 59)))))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 27) (.gate .or (bit 48) (.gate .or (bit 28) (.gate .or (bit 60) (.gate .and (bit 6) v0))))) (.gate .or (bit 29) (.gate .or (bit 50) (.gate .or (bit 30) (.gate .or (bit 61) (.gate .and (bit 9) v0))))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 31) (.gate .or (bit 52) (.gate .or (bit 32) (.gate .or (bit 62) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1)))))) (.gate .or (bit 33) (.gate .or (bit 54) (.gate .or (bit 34) (.gate .or (bit 63) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1)))))))
  (.gate .or (bit 35) (.gate .or (bit 56) (.gate .or (bit 36) (.gate .or (bit 64) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2)))))))
private def sample15 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 1) (.gate .or (bit 24) (bit 58))) (.gate .or (bit 3) (.gate .or (bit 26) (bit 59))))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 5) (.gate .or (bit 28) (.gate .or (bit 60) (.gate .and (bit 6) v0)))) (.gate .or (bit 8) (.gate .or (bit 30) (.gate .or (bit 61) (.gate .and (bit 9) v0)))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 11) (.gate .or (bit 32) (.gate .or (bit 62) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1))))) (.gate .or (bit 15) (.gate .or (bit 34) (.gate .or (bit 63) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1))))))
  (.gate .or (bit 19) (.gate .or (bit 36) (.gate .or (bit 64) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2))))))
private def sample16 : BoolExpr Nat :=
  let v0 : BoolExpr Nat := (.gate .and (.gate .or (bit 23) (.gate .or (bit 44) (.gate .or (bit 45) (bit 58)))) (.gate .or (bit 25) (.gate .or (bit 46) (.gate .or (bit 47) (bit 59)))))
  let v1 : BoolExpr Nat := (.gate .and (.gate .or (bit 27) (.gate .or (bit 48) (.gate .or (bit 49) (.gate .or (bit 60) (.gate .and (bit 6) v0))))) (.gate .or (bit 29) (.gate .or (bit 50) (.gate .or (bit 51) (.gate .or (bit 61) (.gate .and (bit 9) v0))))))
  let v2 : BoolExpr Nat := (.gate .and (.gate .or (bit 31) (.gate .or (bit 52) (.gate .or (bit 53) (.gate .or (bit 62) (.gate .or (.gate .and (bit 12) v0) (.gate .and (bit 13) v1)))))) (.gate .or (bit 33) (.gate .or (bit 54) (.gate .or (bit 55) (.gate .or (bit 63) (.gate .or (.gate .and (bit 16) v0) (.gate .and (bit 17) v1)))))))
  (.gate .or (bit 35) (.gate .or (bit 56) (.gate .or (bit 57) (.gate .or (bit 64) (.gate .or (.gate .and (bit 20) v0) (.gate .or (.gate .and (bit 21) v1) (.gate .and (bit 22) v2)))))))
private def formula : BoolExpr Nat := ( .gate .and (.not sample0) ( .gate .and (.not sample1) ( .gate .and (.not sample2) ( .gate .and (.not sample3) ( .gate .and (.not sample4) ( .gate .and (.not sample5) ( .gate .and (.not sample6) ( .gate .and sample7 ( .gate .and sample8 ( .gate .and sample9 ( .gate .and sample10 ( .gate .and sample11 ( .gate .and sample12 ( .gate .and sample13 ( .gate .and sample14 ( .gate .and sample15 ( .gate .and sample16 (.const true))))))))))))))))))

private def program : List (Bool × Nat × Nat) := [
(true, 4, 6),
(true, 8, 10),
(false, 134, 136),
(false, 16, 138),
(true, 14, 140),
(true, 12, 142),
(false, 22, 138),
(true, 20, 146),
(true, 18, 148),
(false, 144, 150),
(false, 28, 138),
(false, 30, 152),
(true, 154, 156),
(true, 26, 158),
(true, 24, 160),
(false, 36, 138),
(false, 38, 152),
(true, 164, 166),
(true, 34, 168),
(true, 32, 170),
(false, 162, 172),
(false, 44, 138),
(false, 46, 152),
(false, 48, 174),
(true, 178, 180),
(true, 176, 182),
(true, 42, 184),
(true, 40, 186),
(true, 50, 52),
(true, 54, 56),
(false, 190, 192),
(false, 16, 194),
(true, 60, 196),
(true, 58, 198),
(false, 22, 194),
(true, 64, 202),
(true, 62, 204),
(false, 200, 206),
(false, 28, 194),
(false, 30, 208),
(true, 210, 212),
(true, 68, 214),
(true, 66, 216),
(false, 36, 194),
(false, 38, 208),
(true, 220, 222),
(true, 72, 224),
(true, 70, 226),
(false, 218, 228),
(false, 44, 194),
(false, 46, 208),
(false, 48, 230),
(true, 234, 236),
(true, 232, 238),
(true, 76, 240),
(true, 74, 242),
(true, 78, 52),
(true, 80, 56),
(false, 246, 248),
(false, 16, 250),
(true, 60, 252),
(true, 82, 254),
(false, 22, 250),
(true, 64, 258),
(true, 84, 260),
(false, 256, 262),
(false, 28, 250),
(false, 30, 264),
(true, 266, 268),
(true, 68, 270),
(true, 86, 272),
(false, 36, 250),
(false, 38, 264),
(true, 276, 278),
(true, 72, 280),
(true, 88, 282),
(false, 274, 284),
(false, 44, 250),
(false, 46, 264),
(false, 48, 286),
(true, 290, 292),
(true, 288, 294),
(true, 76, 296),
(true, 90, 298),
(true, 6, 52),
(true, 10, 56),
(false, 302, 304),
(false, 16, 306),
(true, 60, 308),
(true, 14, 310),
(false, 22, 306),
(true, 64, 314),
(true, 20, 316),
(false, 312, 318),
(false, 28, 306),
(false, 30, 320),
(true, 322, 324),
(true, 68, 326),
(true, 26, 328),
(false, 36, 306),
(false, 38, 320),
(true, 332, 334),
(true, 72, 336),
(true, 34, 338),
(false, 330, 340),
(false, 44, 306),
(false, 46, 320),
(false, 48, 342),
(true, 346, 348),
(true, 344, 350),
(true, 76, 352),
(true, 42, 354),
(true, 92, 94),
(true, 50, 358),
(true, 96, 98),
(true, 54, 362),
(false, 360, 364),
(false, 16, 366),
(true, 102, 368),
(true, 100, 370),
(true, 58, 372),
(false, 22, 366),
(true, 106, 376),
(true, 104, 378),
(true, 62, 380),
(false, 374, 382),
(false, 28, 366),
(false, 30, 384),
(true, 386, 388),
(true, 110, 390),
(true, 108, 392),
(true, 66, 394),
(false, 36, 366),
(false, 38, 384),
(true, 398, 400),
(true, 114, 402),
(true, 112, 404),
(true, 70, 406),
(false, 396, 408),
(false, 44, 366),
(false, 46, 384),
(false, 48, 410),
(true, 414, 416),
(true, 412, 418),
(true, 118, 420),
(true, 116, 422),
(true, 74, 424),
(true, 92, 120),
(true, 50, 428),
(true, 96, 122),
(true, 54, 432),
(false, 430, 434),
(false, 16, 436),
(true, 124, 438),
(true, 100, 440),
(true, 58, 442),
(false, 22, 436),
(true, 126, 446),
(true, 104, 448),
(true, 62, 450),
(false, 444, 452),
(false, 28, 436),
(false, 30, 454),
(true, 456, 458),
(true, 128, 460),
(true, 108, 462),
(true, 66, 464),
(false, 36, 436),
(false, 38, 454),
(true, 468, 470),
(true, 130, 472),
(true, 112, 474),
(true, 70, 476),
(false, 466, 478),
(false, 44, 436),
(false, 46, 454),
(false, 48, 480),
(true, 484, 486),
(true, 482, 488),
(true, 132, 490),
(true, 116, 492),
(true, 74, 494),
(true, 6, 120),
(true, 10, 122),
(false, 498, 500),
(false, 16, 502),
(true, 124, 504),
(true, 14, 506),
(false, 22, 502),
(true, 126, 510),
(true, 20, 512),
(false, 508, 514),
(false, 28, 502),
(false, 30, 516),
(true, 518, 520),
(true, 128, 522),
(true, 26, 524),
(false, 36, 502),
(false, 38, 516),
(true, 528, 530),
(true, 130, 532),
(true, 34, 534),
(false, 526, 536),
(false, 44, 502),
(false, 46, 516),
(false, 48, 538),
(true, 542, 544),
(true, 540, 546),
(true, 132, 548),
(true, 42, 550),
(true, 50, 246),
(true, 54, 248),
(false, 554, 556),
(false, 16, 558),
(true, 60, 560),
(true, 82, 562),
(true, 58, 564),
(false, 22, 558),
(true, 64, 568),
(true, 84, 570),
(true, 62, 572),
(false, 566, 574),
(false, 28, 558),
(false, 30, 576),
(true, 578, 580),
(true, 68, 582),
(true, 86, 584),
(true, 66, 586),
(false, 36, 558),
(false, 38, 576),
(true, 590, 592),
(true, 72, 594),
(true, 88, 596),
(true, 70, 598),
(false, 588, 600),
(false, 44, 558),
(false, 46, 576),
(false, 48, 602),
(true, 606, 608),
(true, 604, 610),
(true, 76, 612),
(true, 90, 614),
(true, 74, 616),
(true, 4, 302),
(true, 8, 304),
(false, 620, 622),
(false, 16, 624),
(true, 60, 626),
(true, 14, 628),
(true, 12, 630),
(false, 22, 624),
(true, 64, 634),
(true, 20, 636),
(true, 18, 638),
(false, 632, 640),
(false, 28, 624),
(false, 30, 642),
(true, 644, 646),
(true, 68, 648),
(true, 26, 650),
(true, 24, 652),
(false, 36, 624),
(false, 38, 642),
(true, 656, 658),
(true, 72, 660),
(true, 34, 662),
(true, 32, 664),
(false, 654, 666),
(false, 44, 624),
(false, 46, 642),
(false, 48, 668),
(true, 672, 674),
(true, 670, 676),
(true, 76, 678),
(true, 42, 680),
(true, 40, 682),
(true, 78, 302),
(true, 80, 304),
(false, 686, 688),
(false, 16, 690),
(true, 60, 692),
(true, 14, 694),
(true, 82, 696),
(false, 22, 690),
(true, 64, 700),
(true, 20, 702),
(true, 84, 704),
(false, 698, 706),
(false, 28, 690),
(false, 30, 708),
(true, 710, 712),
(true, 68, 714),
(true, 26, 716),
(true, 86, 718),
(false, 36, 690),
(false, 38, 708),
(true, 722, 724),
(true, 72, 726),
(true, 34, 728),
(true, 88, 730),
(false, 720, 732),
(false, 44, 690),
(false, 46, 708),
(false, 48, 734),
(true, 738, 740),
(true, 736, 742),
(true, 76, 744),
(true, 42, 746),
(true, 90, 748),
(true, 6, 94),
(true, 92, 752),
(true, 50, 754),
(true, 10, 98),
(true, 96, 758),
(true, 54, 760),
(false, 756, 762),
(false, 16, 764),
(true, 102, 766),
(true, 14, 768),
(true, 100, 770),
(true, 58, 772),
(false, 22, 764),
(true, 106, 776),
(true, 20, 778),
(true, 104, 780),
(true, 62, 782),
(false, 774, 784),
(false, 28, 764),
(false, 30, 786),
(true, 788, 790),
(true, 110, 792),
(true, 26, 794),
(true, 108, 796),
(true, 66, 798),
(false, 36, 764),
(false, 38, 786),
(true, 802, 804),
(true, 114, 806),
(true, 34, 808),
(true, 112, 810),
(true, 70, 812),
(false, 800, 814),
(false, 44, 764),
(false, 46, 786),
(false, 48, 816),
(true, 820, 822),
(true, 818, 824),
(true, 118, 826),
(true, 42, 828),
(true, 116, 830),
(true, 74, 832),
(true, 52, 94),
(true, 92, 836),
(true, 50, 838),
(true, 56, 98),
(true, 96, 842),
(true, 54, 844),
(false, 840, 846),
(false, 16, 848),
(true, 102, 850),
(true, 60, 852),
(true, 100, 854),
(true, 58, 856),
(false, 22, 848),
(true, 106, 860),
(true, 64, 862),
(true, 104, 864),
(true, 62, 866),
(false, 858, 868),
(false, 28, 848),
(false, 30, 870),
(true, 872, 874),
(true, 110, 876),
(true, 68, 878),
(true, 108, 880),
(true, 66, 882),
(false, 36, 848),
(false, 38, 870),
(true, 886, 888),
(true, 114, 890),
(true, 72, 892),
(true, 112, 894),
(true, 70, 896),
(false, 884, 898),
(false, 44, 848),
(false, 46, 870),
(false, 48, 900),
(true, 904, 906),
(true, 902, 908),
(true, 118, 910),
(true, 76, 912),
(true, 116, 914),
(true, 74, 916),
(true, 50, 498),
(true, 54, 500),
(false, 920, 922),
(false, 16, 924),
(true, 124, 926),
(true, 14, 928),
(true, 58, 930),
(false, 22, 924),
(true, 126, 934),
(true, 20, 936),
(true, 62, 938),
(false, 932, 940),
(false, 28, 924),
(false, 30, 942),
(true, 944, 946),
(true, 128, 948),
(true, 26, 950),
(true, 66, 952),
(false, 36, 924),
(false, 38, 942),
(true, 956, 958),
(true, 130, 960),
(true, 34, 962),
(true, 70, 964),
(false, 954, 966),
(false, 44, 924),
(false, 46, 942),
(false, 48, 968),
(true, 972, 974),
(true, 970, 976),
(true, 132, 978),
(true, 42, 980),
(true, 74, 982),
(true, 4, 498),
(true, 8, 500),
(false, 986, 988),
(false, 16, 990),
(true, 124, 992),
(true, 14, 994),
(true, 12, 996),
(false, 22, 990),
(true, 126, 1000),
(true, 20, 1002),
(true, 18, 1004),
(false, 998, 1006),
(false, 28, 990),
(false, 30, 1008),
(true, 1010, 1012),
(true, 128, 1014),
(true, 26, 1016),
(true, 24, 1018),
(false, 36, 990),
(false, 38, 1008),
(true, 1022, 1024),
(true, 130, 1026),
(true, 34, 1028),
(true, 32, 1030),
(false, 1020, 1032),
(false, 44, 990),
(false, 46, 1008),
(false, 48, 1034),
(true, 1038, 1040),
(true, 1036, 1042),
(true, 132, 1044),
(true, 42, 1046),
(true, 40, 1048),
(true, 52, 120),
(true, 92, 1052),
(true, 50, 1054),
(true, 56, 122),
(true, 96, 1058),
(true, 54, 1060),
(false, 1056, 1062),
(false, 16, 1064),
(true, 124, 1066),
(true, 60, 1068),
(true, 100, 1070),
(true, 58, 1072),
(false, 22, 1064),
(true, 126, 1076),
(true, 64, 1078),
(true, 104, 1080),
(true, 62, 1082),
(false, 1074, 1084),
(false, 28, 1064),
(false, 30, 1086),
(true, 1088, 1090),
(true, 128, 1092),
(true, 68, 1094),
(true, 108, 1096),
(true, 66, 1098),
(false, 36, 1064),
(false, 38, 1086),
(true, 1102, 1104),
(true, 130, 1106),
(true, 72, 1108),
(true, 112, 1110),
(true, 70, 1112),
(false, 1100, 1114),
(false, 44, 1064),
(false, 46, 1086),
(false, 48, 1116),
(true, 1120, 1122),
(true, 1118, 1124),
(true, 132, 1126),
(true, 76, 1128),
(true, 116, 1130),
(true, 74, 1132),
(true, 6, 1052),
(true, 10, 1058),
(false, 1136, 1138),
(false, 16, 1140),
(true, 124, 1142),
(true, 60, 1144),
(true, 14, 1146),
(false, 22, 1140),
(true, 126, 1150),
(true, 64, 1152),
(true, 20, 1154),
(false, 1148, 1156),
(false, 28, 1140),
(false, 30, 1158),
(true, 1160, 1162),
(true, 128, 1164),
(true, 68, 1166),
(true, 26, 1168),
(false, 36, 1140),
(false, 38, 1158),
(true, 1172, 1174),
(true, 130, 1176),
(true, 72, 1178),
(true, 34, 1180),
(false, 1170, 1182),
(false, 44, 1140),
(false, 46, 1158),
(false, 48, 1184),
(true, 1188, 1190),
(true, 1186, 1192),
(true, 132, 1194),
(true, 76, 1196),
(true, 42, 1198),
(true, 94, 120),
(true, 92, 1202),
(true, 50, 1204),
(true, 98, 122),
(true, 96, 1208),
(true, 54, 1210),
(false, 1206, 1212),
(false, 16, 1214),
(true, 124, 1216),
(true, 102, 1218),
(true, 100, 1220),
(true, 58, 1222),
(false, 22, 1214),
(true, 126, 1226),
(true, 106, 1228),
(true, 104, 1230),
(true, 62, 1232),
(false, 1224, 1234),
(false, 28, 1214),
(false, 30, 1236),
(true, 1238, 1240),
(true, 128, 1242),
(true, 110, 1244),
(true, 108, 1246),
(true, 66, 1248),
(false, 36, 1214),
(false, 38, 1236),
(true, 1252, 1254),
(true, 130, 1256),
(true, 114, 1258),
(true, 112, 1260),
(true, 70, 1262),
(false, 1250, 1264),
(false, 44, 1214),
(false, 46, 1236),
(false, 48, 1266),
(true, 1270, 1272),
(true, 1268, 1274),
(true, 132, 1276),
(true, 118, 1278),
(true, 116, 1280),
(true, 74, 1282),
(false, 1284, 2),
(false, 1200, 1286),
(false, 1134, 1288),
(false, 1050, 1290),
(false, 984, 1292),
(false, 918, 1294),
(false, 834, 1296),
(false, 750, 1298),
(false, 684, 1300),
(false, 618, 1302),
(false, 553, 1304),
(false, 497, 1306),
(false, 427, 1308),
(false, 357, 1310),
(false, 301, 1312),
(false, 245, 1314),
(false, 189, 1316)]
private def inputCount : Nat := 65
private def output : Nat := 1318
private def hotKeys : Array Nat := #[
0x411a0a007c9b808c82350540e20f809703e6092104834c47e25b41b84e907a82541589801c21dd27308110761e207320f9048831,
0x42085d227012609b20e403a953315096031482c0f604d42288260bca0d018a827067866d07e2020f901b10614e303888e840a1a0,
0xc8c909d21150e780ead8a24d06f08c49782c10ff08ecb8802b093a0f011c0631c3c7003a31cb99da0cc9e20d241c07480fe4bd,
0xe5830506c1ff007dd0c4b20100cc81f846e832099114445c4ed33b0431080064c0f47246bc19c06f876c07259511920b83bc10b,
0x8e1835c30e01509247066684d40844cdc95e07b8dc85a0a93198166075c0c06a599b4e4275e83a24001b46ba08a0f68a602d2111,
0x31889242462563008930b2e02831682f40d20d00c213482ea4d1c0e9fdd05a4e425dceb45f607c31a93701b660314b92949b3393,
0xfd80315e61f743d17b41702c21c94eec52cfb64278656c184bf41a8cac5d42e79d380dc26601816448c43d232f2738b114dc0b7,
0x2e3914c5011a41b915406ad2ca1b01800b285542904825a6c25459813b11ca4e217e9300b5838a58b092832d1a00f2809c1802f6,
0xa5f84826722e21560a68d6016614512b09485cf0c48bb59c85e82438c845f44a9998c71d83e4df8db46b83de35930a922c06caa5,
0x3a07e8b96483313981064e02001204241b81ea32ab6480f08910fe18acd5133a9dc153050c38ea3f354182208b3ba8d1a8eb1b8,
0x2bb09546a26ac22812e060b47da3e003406624600b04487113cb1211fd420e6540e612d455727e0ec036830082915f53a4168939,
0x8813a868730e1b19614bd251f03c97f09c628c1a148066671c814e87a0bfe44017c8d7299896708e03201984ab91d53aa8f739e,
0xa24a82805e12100a144a8ed21b12891f45502a5a634e8569a7d50c8847c89e50f1840a8a32b4e2482864c25f907ac63a21786678,
0x1c260e675d25244680d00ee606179db880161060c085f0c1651b17f53d04961d63359798bf25741b45321c3024829a19d63a11fa,
0x8694606c2104ab2ac853989371a2a1700644c2098058cb0838b97bc89a55cfc112202f82140cd05e072886450c1b5d22c0d0783,
0x1a900aa37b28001286488b719b5a089385068530bf97d025c5e426a8a6e37cbbd56781a82c257316392a8f04284907b8b461e7ef]
private def records0 : List Nat := [
0x26f19bd34901,
0x26f09bd22f41,
0x26ed9bd63d41,
0x26ee9bd74881,
0x20519bda0a41,
0x20529bda2ec1,
0x20a59bde12c1,
0x20a69bde3cc1,
0x26eb9be34801,
0x26ea9be24b41,
0x204f9bea2e41,
0x204e9bea0ac1,
0x20a29bf21341,
0x20a39bf23c41,
0x26e89bf74781,
0x20f99bfa16c1,
0x20fa9bfa4ac1,
0x204c9bfe2dc1,
0x204b9bfe2c41,
0x209f9c0a3a41,
0x20a09c0a3bc1,
0x26e49c0e6ac1,
0x26e59c0f4701,
0x20f79c164a41,
0x20499c1a2d41,
0x20489c1a2cc1,
0x209d9c263b41,
0x209c9c263ac1,
0x21b79c2a6a41,
0x26e19c2e7c41,
0x26e29c2f4681,
0x20f49c3249c1,
0x20f39c324841,
0x21b49c4669c1,
0x21b39c461d41,
0x22209c4a7bc1,
0x26de9c4e8a41,
0x26df9c4f4601,
0x20f09c5248c1,
0x20f19c524941,
0x21b19c5a6941,
0x21b09c5a1dc1,
0x22749c6689c1,
0x26db9c6a9a81,
0x26dc9c6b4581,
0x21ad9c766741,
0x21ae9c7668c1,
0x22719c7e8941,
0x22709c7e2141,
0x8b626fb9c829a01,
0x26d89c86ab01,
0x26d99c874501,
0x21aa9c8e67c1,
0x21ab9c8e6841,
0x226d9c928741,
0x8b567049c9a9981,
0x8cee6f99c9eaa81,
0x26d59ca2bb81,
0x8b4a7019cb29901,
0x8ce27009cb6aa01,
0x8e7a7049cbabb01,
0x8cd67019cc2a981,
0x8e6e7009cc6ba81,
0x8e627019cceba01]
private def records1 : List Nat := [
0x221d9c627b41,
0x221a9cd67ac1,
0x22169cda78c1,
0x22179cda7a41,
0x22139ce27941,
0x22149ce279c1,
0x226e9c9288c1,
0x226b9cee8841,
0x226a9cee87c1,
0x124a4e03720e4c2,
0x124d4df7728e5c2,
0x120b4e01678cfc2,
0x26d69ca34481,
0x26d29d06d081,
0x26d39d074401,
0x26d09d0f4381,
0x26cf9d0ee581,
0x26cd9d134301,
0x26cc9d12f601,
0x273f9d16e501,
0x26ca9d1b4281,
0x26c99d1b0681,
0x93f66fb9d1ef581,
0x925e7179d22e481,
0x26c79d274201,
0x26c69d271b81,
0x95826f99d2b0601,
0x93ea7009d2ef501,
0x273e9d32e401,
0x26c39d372c01,
0x26c49d374181,
0x977a6fb9d3b1b01,
0x95767009d3f0581,
0x93de7259d42f481,
0x924671e9d46e381,
0x99067009d4b2b81,
0x26c09d4f4101,
0x976e7179d531a81,
0x956a7259d570501,
0x98fa7019d632b01,
0x9afe6fb9d674081,
0x97627019d6b1a01,
0x98ee7259d732a81,
0x9af27179d774001,
0x97567259d7b1981,
0x9ae671e9d833f81,
0x9ada7259d8b3f01,
0x26e79bf65941,
0x214e9d9258c1,
0x214b9d965841,
0x21489d9a57c1,
0x21479d9a5641,
0x21449d9e56c1,
0x21459d9e5741,
0x90726fb9d0ad001,
0x90667179daecf81,
0x27409db2cf01,
0x904e71e9db6ce81,
0x8b7a003f7000883f6000958e500888e04184f67689c1e0b60ebdb4de7c85,
0x8b6e000f70008840200395b2503889a22a9dbe2e08b7e04184f626394125059cae7689c1e0b611c1d7be9c45,
0x105641612b64151113467d11545b53b7c5c3074c4c72824ee1395ce2b05b08e0ebdf55e9bc6,
0x256382a622382c222a82ae5038d062dc8b76771df57303a6263941672b9c560b611c1d7beacc5,
0x437b0e3c3750e1444925041f911545b53b7c5c310644c7395ce6f05b075eda707369bc6,
0x870e1c0871e1bc927622a95b250384022dc8b7677392864a2883226394125059dc272b9cde0b611c1d7bee745]
private def records2 : List Nat := [
0x62c4aa18248e2020c62b0c2088cc2911c3a84cd107ce7339ec17b9e74a1fc4,
0x8af62bf8aeac70ade8f0ad22c58ac22ad8b3ed81cbe8b8230580909005,
0x47071c2c7019406fb6b86f5e806ed4286a16005a7085276a9043bb5081901226834070060a09e090825e8564a01df04dc2871b9c72ba88e693b54e1f38e4189085648b95c03e4741148,
0x11877fc185c3a1e0b40720219008f0a1ced5386c18a8f51408c4,
0x46e31b74881e006070301d8ae3981df0a1ced538e418acc5a21244,
0x230bb8830e941fe28f5142883,
0xd2543654c76508f6282c58a7bee0b3ed81cbe8b8220420ac9005,
0x3bf1de72870cd769dd00d92850d42c00b4e10a4ed520877b9107600c140604d15c840c6a31d8c826507477a9de38b1dde290c38322ad4ce218260c5ec4564230c4e3288c064c434954491633434dc30cc0d2a7125c7b18c6e180390441b17c220c49c011e0ef826e0ec81122668262140c89dd0e57515d07349da67109cf670e9c6e70f9c7270d83105ea1139290564a95cf3a545c054b,
0x1df8ef3943866bb4ee806c934ad47085a60050f8b9463bdc883b0060a030268ae42063518ec6413283a3bd4ef1c5808f077c137ee872ba88e69387ce39386c189085648b81d232580a214a29b51e110c,
0x8e0e3858e03280df6d70debd00dda695a8e10b4c00a1f1728c776a10320244d0680e00c1413c12104bd0ac941df70e0c8ace0c5ec45643138ca2301aa56b381046dcf9320800e45c1e01b378604590c1fde416c8d254421b04c01023020262ad5a1df2fd03be09b850e0ec811220f82621408dcfff0e57511cd27699c427399c3a71b9daa70f9c720c417a844f49c9482b254ae79d2bad7508b8d,
0x205789ee05c82c205589e2563926e223928e22a927e0e9825626389f627c9cae7089c560b60eb9c45e7d45,
0x227881520b081720ac816256c889a77f89f20e982567089c560b611c1d7388bc5,
0x499b26549a15f04e2c174098141082c1406c298425134ce7939d418bbb76820c4,
0x17600c840260802a0502e2c0665f0425134ce7939d418bc77842044,
0x2290ad82939f8e123847a4183,
0xb816b6dcc8200391707806cde18004485027699c3a0bd3d01450203c5,
0x5901cad63da24668f0954a1a0224e1d05e9e80a2744fca0c6,
0x8c8231d8c8a31ab38317b103138ca23108cca3259cca9c011048040a085,
0x8e0e3858e03280df6d70debd00dda3738e57511cd2ac8110480b0b105,
0x17085ab51b2822827c998178cf0b17ac1d938dc17a7a4e4af00a2835869f88,
0x11a6c6951a851a600d8168463f10c5b16adb9c03c450a3481d904c4f09548e2138dc17a7a4e4ad15e014506b148,
0x28608cb5131b745ce00a1e785f90cc504c03642d700d5208a31dee4400c091e1e7899e1a651cc1d0ec50038e20f04cda504d0904760501a3b108011e0ef826e14383b20988bbe2e3c89ff3f5742b1751c4271b9daa70f9c7270d83105e9c15922e7920501f3c276c088b,
0x61c3bc59cc5988ac8651180f5e199464b5e89e070640a1ced5399418a70046a084,
0xa18232d44c6dd173802879e17e433141300d90b5c03548228c77682403110371efc36eca1c335da77403649e2678ba104d068141d84d0af44cd93c3c038321e2a4caf94a61e06a1131fef130e4b990077e9df20ef826e14383b2098ebc2ef8b8e3108cca325c89dd7fc395d44fd5d0ac5d47349cca7109c6e76a9c3e71c83105e9c1593b073cef1173c9750e94b,
0x1f2050f469803605a118fc4316c5a81d904c4e2138dc17a3046a1044,
0x1130466a8d8149d1a1ad5983c44f0b7036e1484f1b8b904518eed048062206e3df86dd943866bb4ee806c93c4c1317eae838848f02f4f49c95a2c6578b9d1703a506068220460900510,
0x2cd3311225c7b1b83906c5f0c49c1e3a841341a050761342bd13364f0f10d03878b8c80ef826e14381121408bbe2e39da670e9daa70f9c720c417a70568b195e2e745ceec1d00e76c08cd,
0x9dee4428c0345c091e36787edc789b809c5ac5f321227fcfd2a447817a7a4e4ac91703a04410822048506258d,
0x9e2a310981b08c6e1b097234cc335121ec391e430d1e1a651cc1d0ec50038e20f04cda504d0904760501a3b1081e3e4caf94a61e06a1131fe67bc4c392ba4ad95404783be09b850e04482621408bbe2e3c89dd7fc395d44ac5d47349da67109c3a76a9c3e71c9c360c417a70564ec1de22e792e909,
0x1a50f19918f230620bd382b2760e99cf3bc45cf24a,
0x1a50efd918802a81882f5089e939290564a95d339e45cebcc,
0x6fc2289e93c9ce03c94f0159144258d86750ee91994ee518845c7177c64bd78ee13ab4e650620bc16c2383af7c6,
0x48a382fc3c94f2727a564510963619d4d785df171c621199464b3ab4e650620bd172b24e0e706,
0x958e1ba81561bd81721c7815e1c288320959c2273782d83a0dc3,
0x95b21c081621c381721c781521bc88320959c2273782d8460cc3,
0x18622c3f9bc2d8f02107202190040a3d55b60ad0089107ce73387417bef73ceb5d43ea7460508,
0xc3071458631801106c220c4798899a1409da673d82f7dee79d6ba87d4e8c7,
0x25f270395687b2ad9a0998c08dc41304a7a5564798799f794a48c4015404482625089453783cc4b1a887109c3a0bdef3f1738ebc5,
0x917a461860e464861a9d119e351d8200502a0681a9826e70f9caa0c5b637508811c5,
0x1239c8ed6908f33b8331420d0268400a2263b09a1266c78070648408f976035304dc2873b54e1f395418bc7776f09db37a7061188,
0x9049405079b86879ce5847ec3c470fe50211b2457921209b9c3e0c5b437671af1dddbc276cd989,
0x610760640d01c0a09e2097a4a01370a1ced5387c18bc77841144,
0x101812220f0f3bdd0a5186a18b850b23c8b9590440840882403a5708d0a,
0x80c4402477b9e1e821a4d55a9c03842d410c03e42879e3679f8d37e40d2a0ecbf574489ff1c6e47817a2e5641101f01401c108110480740f0d,
0x80c4402477b9e1e821a4d55a904700e13e42d1e36d94a5410a0a0ecbf5747fc71b91e05e8b95904407c050210220900f4b,
0x4f413d0c8f02f45cac82203a01c050240420440f8c,
0x121bc2c521d630469023605e1187c13034d04c4e21394c17b526ae0fc4,
0x10a0343b1d83d1610077c1373cf4e1f38e41882f45cac9e3bc20740380a03e090088c,
0xf90287d04c03642d700d545c8228cfd5d08b88403a07c9045,
0x1158ef7090880181dff391e162c59f6c0e39397c8ea2e0849004,
0x1242604ad891db6090321ec8693d1c2cb4085e1f034d3abce5305e0e81fb8a022d486,
0x4ac70dd40ab0dec0b90e3c0af0e14611b483a0dc4,
0x4ad90e040b10e1c0b90e3c0a90de4611b48460cc4,
0x8542154959a15e9ea2159928222a9276569928a4a18c22dc6d210b9d3ec0c87,
0x4adf2b9437f0e143870e3cf530de4611b484e0cc4,
0xd74f908db0408e2221481118c22f88b6810200115827dc5,
0x400128040111154009112cfb3db11402c4,
0x45bdee000707ec0112b1c0012f0ca0111144477b64c93788a8e27c86,
0x22db8003dc0022100800e56c940e22688aa7aefc07adea85e597d79b6a42e08b7f535fd760bbe5f5496d1e125138e45c089de1e01b044799b78601594a45850594132343079aa884b19eaa7ac9eafe86a057795ee57e9607d12556a2a4bb3d4553cc690ca262e97237e1537d0310a7450453d0d70cca638974a4f4955e39597837144072444b011226685027329d7e7619d5a75b9cd27699cf670e83a75af39514625c929a0802f0801901e07c0a80446116e3680b13,
0x1194552620f0919945df192c44088ac1334e6539ed5102f01e9c04,
0x5763176da53aec31c752970bebd53e03b84f61110222b22c9192a2aafc22a1827a5446189452504f2d2b14449000c011001ca07282c4cd1154f5b27fc083131cebf3ab4e57383ce7b074f39514a605e1003e02d3e6f7ca,
0x1211483f0a842a3212c2a92b0cf570af4f2d2b842b31845b8da34905a0dc6,
0x908a41f8542151b470685983,
0x744332cd5333163232fcd6732e4d4d32c4ec70753e0320660f92f86]
private def records3 : List Nat := [
0x222045041596a17ce693d9d018bad729c5f0be439598e2da7fd514b9795cc5e58cfa5e182a20fc82c3dc02b210090a242b855e156856a15e85527b395867349d7eb92532040800f03e0542dc3e89934d68f070d,
0x2f415365579e6a54a9d6f04017b9c75ef785,
0x4edf3d8ca093db45c13d862c4a8aabf08a8609e9511863d54ad12b2cf6b212c4cd074c27b131cead395ced138ace7b074f39512e494d040178400781f02a0c22dc6d1a482d69a0c92,
0x242890ae15795b615a95c656a857a7ab9e5e1539edef39512e494d040178400781f02a0c22dc6d1a483a05ad351,
0x4f712174f653d7c861217f8cf480bf219f8a074eb5e72a28c4b925341005e100320c40785c03e1b60a8d4d2,
0x12174f713d94861217c12b1064347240d0e2476042426b6b6087b3d1cf737085a60050ff22963fba44680c32d82cb8c0d82110211808178f1b04c441f0d3584478a9ff38c611c6cb952434655771fa167db01309731f0103844e6f3914eaf3884e73394ce5f45c0e81fa352100c06,
0x800e0088b7a2e080021019ec25009eb7161ec6504a547b69557e1150c13d2a230c041898e7569cae70783a0f80bc2002d94ca89e7410070e70b,
0x15d8c5db694ebb0c71d4844970beb088bcb2b0f5d8b0f632826464a8f6d2aafc16ec8a08061827a4f7751186133408309ecebf3ab4ed1383ce7b0741f01784005b299513ce820e70a,
0x2bb18bb6d29d7618e3a94b85f59d7e1025307e0291d05,
0x4a61299ca5bff17c0e8b01e0b40501c8082019008f0a1c4d339e4ed5386c18bfd7ec08c4,
0x950a53f951653c951e538be879a9eda53582f044208103de738ebc7,
0x9516547950afa14fef414f254d94e2535955e54a9d6e088410207bcfc05,
0x26899a326869a8a683d706809ed26798596162c600e83e1749b02002106c0dd2f89,
0x9e86310981b08c6e1b09723409885027699c424781102f5648b8220420900f49,
0x3766a4805b5231702212ba1b045e61805617cef62ec26685027699cf60be3f39e8f521c5,
0x4c4d311cc5131057e30ed4e30ccc5d04420a4a4a90912186,
0x2665998ba2197e67c99727c19962162c600e83e0641001083606e2e92f89,
0x800e2de8023dc00060fc810613d9da270782d4de01c3,
0x9a8669e9a8e69bd70698c646959aa669181820188468e9ace6a69d8e208ef07297d3505,
0x133742dd338c2e50ed4ce9588c21305e020464909226034d107c1313884e73394c17ccc9a60ec4,
0x242890ae157855a15a857a1548546644991e1b986f61c7888e1c388aa1c0889a56c96e3687da11cb569a0e07,
0x4c9b32842af0ab42b511342bd11542a9111cf672b1c1fbee02013e4c85d212c861217c27b131cf2d3cbce573b44b71b405b0765dc2396ad448,
0x4a6140f8f10a5f4d40e47784,
0x1df8ef3943866bb4ee806c9ee872ba897a2781c1d8e60a1ced539a559031092b104,
0x1ba8e03c0c8a263efc261dd427a5863ab5ce031106eb84,
0x18b850f51bc83d35fa0844741d03c0a48b86,
0x2611983a614ec53b181ebf1f0e7bd97d73a2e8be160839cf02f0fc1100a0408f51d09,
0x4c1d308d7c30a4b05d02248c9268384,
0x123248cf230f2c22f61efca0422bc9093931a2264307224c30d4e891d22346a240c8a92214402184d02174ee215da42144f97325cde327cf9132975632b4ccf1316a430462601310ed4c202092107c2dd0b9562179240d34eaf394ce7338841787e0880ec1c19a08477a5b8360c12f8c,
0x4d1b34ac31d34c7f434ddca690ee340401a93a59a8ad9234c5328ca8d3da48d43a18d4763ab847a32162c53d354cd23410de6a8f91e0356167cd67145cccd2a1180b6c347130462601310b7c2e55885e49034d397cec73914e5338841787e0880eccd0820841582307020c5bcc,
0x4ca7328666326cfa30abc2ad0ad42bd02bc0b902a42a732441787e0880ec1c07a334108ef0c22dc0ccc,
0x44f705844fbe3ae8145c810361ee8e44,
0x96ae5a897065a5cf45a2c5059f972259bc65088108360808810f87,
0x4143e8420d88f89303e7430b6548448e8868244931052188,
0x11bafe21bd7a61bed921c04761901c27936ce31c2ac1216901f5b65046,
0x11b8f7e1b7650e19aed3872b7b896b301d3222ca5a02439a4e2b088b217101a2243ec6,
0x4a8d7d0f7d7a0a552a6ca4dbc3343d872642d6548f17c605bfe20aaf16dca11291ca9527f4a093adc1892e4fc08c4c00e0f8f688,
0x12a35f43df5e82954a9b2934a472abca953adc188237bcfc04,
0x3b11f42607cecf62fc5f3a9c5f098e2da4b9794e875f87c41c110074a40791d07,
0x10584157054468319f6fab98970fa260acc4,
0x786d386dd1b246e334ad47085a065f905a0242202210103407d68ac058c4488,
0x12d7cb699f0b6f978b75298f82dec403140b811080c0982a0b9069a2dc3c007e2745b09071c6,
0x9e967768580900e82303e2108b87,
0x105844f113dc4f913ec7d03206c8bc4,
0x455f9f056997856f3e057514057b1080c49c1202c1c74b27786,
0x3d4131f6e132b3413368313421709c152e8be160ec1073bb38e7485,
0x163857f478fc361026107cfc5156c59f6c0e73397d173b0090160f020e77671c8,
0x4f8b0c1c30d4e8920e74fe2d8843782002117497c6286,
0x269b9a7a698936a6a1937a4e093873c6740700e4f185,
0x123cc8ed23e48e7151a43b8331340243836f46604,
0x91924679187961e7a45ec3c486fe502115e484c4c186860e9d0d4454923a4819d5e631a83c7784d985,
0x10aa42a30af4c890accac5323c9412b2cac91154ad124ecf553254945250c347106412b131ce573844e6f3915cecb705a0c84,
0x264d994215795b615a994e57195ae15e9eca7ab9ea6153908e7e8825620c868f4c4cc7089cde722b9d97e0b43,
0x264d99421578702429994e15a870e42d90b215e871e431854e1bc908ed425e96e3680cc5,
0x4c89323c3750a8c8410dec2a9212438f0af48630e142b32164941115493b3254fd571a9ed90945250cc135073a81a5bcbd3900748,
0x26869a26183861a9d4dc9c26283,
0x19d8fa15fb6253b705b81970764e37953221070442184246,
0x13d2cf4d0741088e83e2108b86,
0x488d224c2dd22642e50b8c2035c6c65f04,
0x152362b38fa18f17a4d89e0501c080642665590d48a92608c6,
0xb842d5a9461a43758dda37abec12bcd58519cc90603b00c0e0484f2d09b5951e5996703be1439daa71c9331f6405600315ae0747,
0x27c48d8100580a1f433b2fca718e3030dc9e03a662e9d7e715a1a90d230240442283ec7,
0x888e56388aa5e188960fd83f2101f700e2389323ec4c45,
0xf40d71a5285a9bf3847dd8b407c221085ce4496001a58c4049]
private def records4 : List Nat := [
0x46e3df86dd943866bb4ee806c9088b9c2b01a58cb106,
0x3f26a4515945a517c817befa83,
0x5d884158530e05088af7afc044f4423082778eb86,
0xc31164549508b6491c422f8106315861044661488e1d47ddd2a0438c1fc5,
0x4a8b2a3ca857d0a7f7a0a792a6ca7104504c413fe040fc06,
0x21ba86f6224871e001870e0088702003889e2de83fe22888a67dcda08a4de4c05,
0x21c387021c7889e1bd80121ba802200088922db83f222888a67dcda08a4da4b85,
0x1147c525146c52b3bb453302e1182405846e9006,
0x40090044203000c15911241610dd44f10dec3791f48acf988a2626b86,
0x800600883fa00482a62279f521c0870a1c3871e7fd9fea7fb8b822df8bbfb766ce054c9c5ac5f320391ed9a631c41c4631581114850788e27ac88da22988a3c709f374017368f9c20204204b051c8985027dcb,
0x52e370be10d8be70a05ec5b8c5d3b4c9f80e8f12944,
0x6eedc950dc0823f84281c049a1c1e481c2c1119406fb0435ae1bd446e806ed130d26aad4e01c216904a30561157db2a08d846872b25827b04a6a3383004dc287134ce793b54e1f39a4ed107a4cd1c2c009047169031926944a,
0xb5426700230b48202620ec8b16c2365411b08d1c4271b83d47097c3,
0x33b2fc800a9cb70b1a2b08ad2fb46de723c8018b3e5404f672f9da32a41e933470b002411c4a60909,
0x25e095865e783fa5e2888a22788aa4a087021c2870e4bcfb39b8e86c85,
0x978e56a979e101977e7ad88924ff86ea49d86f61bc871e803928a4a193125e7d8451b473b1d07,
0x10b163032fd0233145e332f1ed130c3e5dca6901397f3bc0e8324c297c6508,
0x48c322f48c90c1c30d4e8223736d86284,
0x13464d453f66b8341e323404d5333e744332ccc532fc2c50b2e304910217be6d99664ea7d97f0842026b01f9846288,
0x14905e3efc34d0765844798e15fc57b15d4e5338dd3183e2fe1211725408c1608,
0x130069b1a54361a8682189806cab416a94e00961145c8407e47aaeca03ab5680588,
0x25f0a5c5f39b86047d8f04e03,
0x1258694bfab4a90622e03f1337564f84,
0x4a07001c4550044445000cfb08a7ba01c4,
0x266e85ba67185ca171ac42f63c6909a566989a6e69e9a866a3d71194b47c899d26f6187cbb94d21a3a6b39a9a92018201884763cbe9980ec1f0823bc6507,
0x5f25b2083f0fe9168197e4168093fe1caea239a40fac6088068890145644048,
0x8d3634a8d4341300d9203a851f332200c1815c0ef9c7207d630440620682481401cac89,
0x90a242b855e56d856a57195aa15e9eae797854e49d88aa42e92827b290c242f868e20c8256263928a4a19cae7089cde72282d73ad443,
0x269e9a8669b9a8e698d70695c64690cb53e083e041085b1fc65c997e6629997a21f2f2f14c7c08062808406196268e9ace6a69ce6763cbe38a0e8320660e47787,
0xf44581bd457ee4057b974a577971659889d050cc1705476183a3a40f03207c0890a07,
0x9eaa7abfa1a8068e20c82562639cae7089cde72282d73b0a43,
0x2385ca0383b5c7d78e56373d44734ae22ac1602401f282ac87,
0x23419ff60ab871e0b0870a2789f8249d83a6041883227c9cde7079c560b5cca2f5620c85,
0x457f15ed8e15d51e15bc59f15a5b0156ce5f4bc160230484a08b86,
0x467dee015107fc161113c4f72504ad73d94f2f211d02bbeae6074c347106427b04ac945250c4fb3844ed139bce4538ac16b9d45eacc4,
0x8e0e3858e03280df6d70dea3958dcf51205e8168dd62af9cd20b5cea5e5c4160230220900989,
0x36a410693e4787ffcb60c48179f8e106c7df8b5f1518818f4d353245719c3b0c81a060090381400c143826e0ef9aaf193a12d30841250120ac4f2f4d95046e25c6b39a9a7e99daa70f9c7276383a08a0f416b9d07c0b87,
0x850e0e0e363235c787f40695a9043e4395ffd511daa73494b0a8050200480b0ac87,
0x27bc953e6308caaee03a0f80b5ce04005e0c07,
0x35a528ab48c401544b1a88e700a03e05eebc5,
0x83fa33e82a60a8aaf00c3d83,
0x8d0610182ae0ac82c281da0327ad941650483a6041898f735f472b9c1e71582d566f7c3,
0x15993ad986af9840178d0408ee8c1cae93f4f4831d2fe6681281f0225bc6,
0x4ac33d9cf51212cfc10aa42a745e3e8611b46925a06,
0x140e6fc2e9ce01407cf344,
0x1ea048b263c48f2655cc266cb05d0140b0f25e1e0100ec10d3b904e8146,
0x1023ce1b15e0c42,
0x1077ce3923e0c42,
0x1074ce2b1f60b42,
0x11cace695ccb802,
0x10764e372120bc2,
0x10d4ce553360c42,
0x1020ce0f1160b42,
0x131c4ebf9512882,
0x11094e753c20c42,
0x10d34e533020bc2,
0x10d1ce452de0b42,
0x11064e6f36a0b42,
0x12084edd670cc82,
0x1167ce5f4c49702,
0x127a4ead7a0f282,
0x10224e1d1320bc2,
0x12474eaf718e182,
0x11334e7b40a0bc2]
private def records5 : List Nat := [
0x109eced12660b42,
0x1359cec79f53d02,
0x104dce1f1ce0c42,
0x11994e65548a782,
0x12e94ec38c91782,
0x104ace111860b42,
0x10a1ced52ae0c42,
0x1131ce573ee0b42,
0x1107ce7338e0bc2,
0x1134ce794360c42,
0x104c4e211a20bc2,
0x12abceb78250302,
0x10a04ed32820bc2,
0x4ad91134159115416124ec4f12b3caeb2b8cadd850e65158fa3ed08c6,
0x840634188960ab88aa0b09276278b99456ac47d1f60700c87,
0xc3116454561eb21107c0807ddd1a035828107,
0x4b073014aa02ca78f2681784115e0100868139f77728146,
0x13c82caf014cb97458099b5709953c0c98f261c04100f44188460447ddddbb9760eb8a,
0x18a845b86045f8b0c62b03e1f77467f04,
0xe5cb0578ae1e4360580a160e65514f3408469343751c0455f8270cc17054021d27a20c4230223eeeb87,
0x2b6206a221f8e10442d0b82c3a0d74a03858e0e3808df637a8dce52c80ae70b0088242d43faac89,
0x90a256a90ae7a9855e15690ba7e0856a159857a8208fa45e309a4b4f2dc6d07,
0x95ef5f15fa05f96068d01861cef446c1084908c046e56e098081ca1863521987c07e07c7,
0x12bdebe2bf40bf2c0d1a030fa20b2cd8491021185e148685b94e5fa763e8762dc10971f04c95272a440c308835219a0e0f80fca,
0x310534da4d880a9b81b202eab1fe2401557e1143f0342e3d8702dc62edd4a71342bf13373b132a7d0931fb1751b82e8f4654842100ec2440443ee8383e03e266078d,
0xa9cbf18bb3b18227d0982b2a42220e03f2305,
0x49a1ba899b38099522898fbf09877a2108403b0034eb86,
0x310534da4d880a9b81b202e7f8bd8607ec484ee38245db884de709b13c0e0ecc961412b891ee6160552ac4034cba0257a32a4ab042100729d84880887dd0707c07c4ccf,
0x125869411b6b411c444290fbbab0fc8084,
0x12c54b1bbd0b21e083b55abd43090c02046248984a908f0890a33fc448bdcadc39430c6a1f7410e943e43b75607ca,
0x33b1f42bf6c4a76e0b709162e091ee61612a64404441c8145,
0x4961a5358ad28e558cc040c2110ea290daa0275a7104,
0x33b1f42bf6c4a76e0b76e429251772a12a6440d841c3445,
0x4af72bf4fe2c0cb60e761883c8546e84,
0x270115751747e2834f44e93b041c71c5,
0x1433d411b8236096146a9442b6b4af956e31099a58fe2dba2210920210af42ad0a9201a65d000038321ba6868148bb9507ab204a074288c48284e199727198a4182e0a8443a8a436a748618d84048386,
0x2626988e6289882bf1876a71862b77c43f0489532501108229c5047,
0xc55c64314b4585b254421246d40707c74a6f05,
0x2e15a82d410d93e541201c90c45c77c1b2bc268500842c301c4e47,
0x2854810111086316c711fc6d4e33ad4081f45,
0x50b5020ac30822330a4470ea36a719d2a040f81fc6,
0x9f9a2011fa3543c7ec91c3021a3246c92126a29c95c1a0f8d464680f806a999f2b11bc2f1f2292110a4698d01227db8d334108404d66a00fa6604005e0ecd,
0xff81d14ce65151a5309e1afa14b70d3d052ac4854d949acd5e0cc6682e3e302dff102db94224fe9412122098ae100fc80d12e0f80381e022018f68d,
0x8ee63bc858a3bf8597180f0a922043d28bc3d9fcc3ddecc3e0acc183b1401c5fc0fb1b5fc6207,
0x243a90de43d858b6c059718248810bd8f56d8611b2e511c2771f9a6810ce4698486a00f0bfb8304e6607,
0x10e8b4281945c374fdbaa011c5701f04e2644,
0x91be46d91ca48491d70211e30f11ee47eb8d04ee083,
0x8fa63e68ffe3e390263e090363dd901a3d9b390841b18a01a0dcc487,
0x22f204b1461e0058b8d10de7a390ea43ddb07256c433910a343500800e83203c05ed9c7,
0x49a1266eea2654e0263c8aea0ba122c5c5d048f730b07a2108403b041c8146,
0x107076279924dba6ce3e2c70ab01f04e5044,
0x24465403650096287fc8a7a1212111e08c8dc220174969009,
0x23419fce0ab82b31c4991f65623e05,
0x4503e042978269f0fc53c0ec013bbb41c71c6,
0x10e149410e3c4550de444513c503b3687d9cdaaf4563d86,
0x89ffe402ce28782d741300d90fb46a4003,
0x222792821c0870a1c380a7366c83,
0x88921ba92761bd86f21c7a1b64a1928a7ada0324b19416504e6d4a1452513a1475a778ab6c07502153147a221480417cc8044420e46316c7b758711fd123690d202b3e3c1d50c4e403d8537bcccd0c5eae1fca53c9fe6cc784b00357a34411c04af4d1b49100007030604d8971b83ec9c044918868110481041181014c42429a01a953ac4cd1,
0x2317f8431ae7431dd54320b28651683138c8ace31032890c5e51022c240225042b05,
0x175a70aca6ec59703bd4a00e90df8719c620651180c862f2881162b824022088a086,
0x25b1fc42430044580825481c954ae2c8a2034f441102f01c2080a03a08ce709,
0x222486ea49d86f61bc8067326b83,
0x8b6e4fef707ad83fe7d93693211402c5,
0x1c68e4f008d95887c23850c33f350c7234dc683c080d70241986a009c8]
private def records6 : List Nat := [
0x28105962f2196340400780e9a817f6ce0bc7,
0x487521bc87b0b142cb8c10217be622b7f23cdf2c87a049e10ebb62b6219c8a92309030880c42003c07461023b502fed9ca,
0x3961e6f0f7e502115e4849152461206110188476a0d985,
0x1f0162c690ed3910ef0880c42003c074d701f18408ed40a,
0x1ba89a138099b22899500098f619d4084201e63b2034e706,
0x494724fc939114c4517387dc2,
0xa12bc75d1ca7007e10be430b5102e6d06116e47a4187,
0x284afb96662965650b46541211042f90c2d452204403a6d06124b2dc4489,
0x8d36600d421b21431740821b5c450e36ee0c04b0000702c0a4ad81f39c2800c07,
0x23838e16380ca037db5c37af403768c8730ecb9caa0585a4b105,
0x1056c20119fc6811f2ac02,
0x105541fb19e467b1eeab82,
0x2626988e6289882bf1876a71862b73c02e044631c4da202af61f132a64a47609008901a122702089,
0x27b44839435d50c4e3758c5e37a8c6a37d8c763808c823838c8a385b3928310d74e4e80c04b10c5e02c5a4a402405804425c100a64ec0b8b,
0x464118ec64518d59c18bd88189c65154aa4024022040a086,
0x22eeeddc72d9ca0fb4fa4103,
0x234af5c34d82ce35082d6c03640387dabb0784005,
0x871e872a1b64a1928a7ada0324b19416504e6d4a1452513f788519d452045d618c712ac080104216c7f09238ceb5f587d7528107,
0x3121ed0d0e4301a18b596e18b6c47789f430e4ecce2fcc429d392dc190dc431781f02810008eb29009c1627606208c220970380b89,
0x1870ef567316622b2194460386a243d8723a110f758862f03a2d2020f81382c4ec0c41184412e0708,
0x8b7a501f7080c83f2228fb1324de01c5,
0x1698f35751e881a1000bdf88427bce708,
0x10e3d0e5436c943251405006368e744,
0x2d32072ea222ee33148305c151d8130500606822044631c42e020041085b1fc0d3d13c03980d08003a0bc050060fa11cb,
0x1260468b90c3c6d6a14817a3046e1044,
0x45b70007b80044201001cad9281c44d1154f5d282ca091704bcbf8354439c5bf1147d8992718eaf7c6,
0x3ab203666787e07c208ef1940772f87,
0x9936650855e156856a226857a22a85522239ece56383f7dc04027c9994e64accd4c223e42e909643090be16d9ea67a8910a16ff05e005cbea2c4860bc232484c45c86c8b47e7c05e1f29aa1797c717d7f26a5766ec340a43ecfb1322100bc0523000c1f81f483104778ca3633688dd1,
0x457b15fc57563856f478569162c5614c61602424e08c9006,
0x4e4c688d944848e13b8fcd34026100f9b13a263cd5115445d11dd60bebf9352bb37651a6044668e332da040c2290c4491808288c222574842874c6b20b62854e2253cfe6d10157b176128a80000e0603c0581e048ae8d88d14f14a33830018245a2cab30021701a439c5bf444c5c11f6e0c1881a100074451f62644e0843ef05e9c5cf2308ed21d2,
0x25ba96de5bd94c2018a02104c1505c83314e3222e88ac4c201f9a47091b27217038d170be04f4b116d3140bc5b097229219117164e86c96422d1637c0162a4418a2f7a17da5f8b541da97ee081845feeed23010602a08a312ba4217cb305905b17be88c929e7f17afc46319a5e07daa23a251500001c3a1440c0780b03c3c2f80915d1b11a2e9278a519c1800c122d165598010d00d21ce2dfa2262e0d9d1e26c4f038050c94f550e61600a008104e1372e0500741f169010fb7060381183103a4201780c4e2e79183e090d1d4f,
0xce9b11fca893981e892941f1009ff150b9278bc35121ec391d02e6b343c2f4be4e1372e0500741f1690153d543985802802041df725b459d1e26c4f038050c82e595ca519c1800c122d165598010fb7060393a02312e0c40e9087de0bcb,
0x49a9202804448204350ab04f2a47320e9103446,
0xaad5a1014a34c4b1ba888bb8cc520c170547604c140181a4c0a345c4c08c895a1b22d22268739f8860b822dfad8b51e2f76435a94496d1d4081ec22148040e4111087dea18abb18c5b6e06079c47f6c5f41f6e5f5ce8251500001c2e582c0f0f0be4e1372e0500741f1690153d543985859d1e26c0915d464d51b3a49e2946706003048b4595662222cd0045c2cf5143fc3a1447d0cecbf29cb7064370300a008102f44f038050c809c7d80e4e808c4b83105d1d09,
0x6b4a51563a810110a402022210c62d8e23fa188b12a200aa69904542bc9637517c2c013bd101c8690701a73c0e8213b93a4e70c,
0x13d4cad53d54fe72b441ff2b2d1172f0cfb1328e2308b71b473a0188,
0x256cfc0226840287388abdc0b6a22283f2228fb1328e601c5,
0x4082101042b40dde880d77a96c2d84fc2da45a2dbd0d92dd62e2deca6518403140b81980fc31080c0982a0b906629c6af911725344a2a0181f60f0f001d0b01208424e89c9662d80673c0e8678ca014e752,
0x12b1c1fb111fb811541ff112cfb13283a02c4,
0xcc0a30691705086c9042d2a07e4c5ca4fdc7019e066894540303ec7301d0b01208424e07432c9,
0x8e47b218b120c030d56478bebc1f0274ec08c4b8315129c07,
0xf1c28bf29c01f82d21b2d545c8228c3ec8403e0749045,
0xb8cc5222e83225e171342151d8130500606930227a251500001c0c0271f6038f00e64348380d01d0b01208424e7760180503e73c0e93,
0x2ab56840528d312c6ea2262e36c8c55153f20cb34c417274a8054351047604c20050060a81a3d13347807301a100074fb1328e20180a03e0fc11cf,
0x1326cca10abc2ad0ad444d0af44550aa44473d9cac707efb80804f93212cc952174ca73d4cf51e0b58218485f0b6c88322142dff002e55896af505e4331e11b1a99a98c3010d39111f7281112364ee9208e13409a3ce4261002853099513a263b142263cf9b69bde261c8055ab4a50963750000390c72310e0f016078984901382c78e0c40d0803ec4c9de3767770761181407c1f8df046076e714,
0x10a09a20a48540111bb810ddc8138e603e3444,
0x4b6f2dd4b692deca62d84403140c8108b27098b210a8b1b0b8b1541af46296ad61c643111711914326113f8a91452e05141a38cc0ed4ea040c2110a402022210c62d8e23fb88c63343d872122cfbd4314a4bbc0a553ed4a47283d11d172513bf811372f0d133d50bcb44b7163bc4f7d2e161c2a36ea9e99c7d0e08a1887a08a7fa72950ba369220000e1d0a2218bc17349c326ec3c0581e1e17c123e709b9702803a0f8b480a9eaa1cc2c01401020b3a3c4d8122ba8c9aa365808d17493c528ce0c00609168b2acc44457a2781c0286466818008138fb01c9d0118970620b88,
0x2017806a519947251da2528a3d193519c1800c122d165004f664e0888cdcbd2e04f1400e074050041f218e4621c0c33432169010271f60393a02312e0c47,
0x13da241ca1a3a06512e9882286557711490000e218bc0619a04e3ec0727404625c6,
0x27e22122d380885dac852a42c740328974d7310450e3632abb83012c0001c431780c3209c17c3ec0703c12c0c05,
0x556ad010443408d808428f4b6798fe2a6db47a10157d1ec2a34fe53df7622955482914da488180117a2781c028641701adc0a4b1f608c090141240c417c762701208a01e75a070e,
0xbcc7da947a515ec051792c2886d295a2ac080104216c7f43116254288eedb70bbe2ffa29f23100550b80d7d52921b3154400b382d6d90b47e22122c0fb01c08c090141240c417a7d2701208a28403cebcf,
0x289aa0327ad94165048fb0787808439e0b01212744e03a7d8450cf07432a2da5973af7d3,
0x144cd131d50bcb3edcfff6d110d25d496f259fbcd80a3d798fb528a515371b6462a8a9f90659a620b93a5410f30a86a208ec098400a0577030542df43444e6601445462e10cdd9005ab6e177c5ff9c2cea784a2a0180f0160797c9b9702803a0f8b480a3c4daa8730b0050040805c06bea9490d98aa20059c16b6c8122ba367493c528ce0c0063ec46c9e810a442c5a3f1109160785e89e0700a190021f60381e0230240504903105e9f5423b2798074e,
0x8172058815610183fa103840a80c9eb688e94165049453c136dde7a84b2e6db02182ef82ea51e88c7bdedc0bfbcc4c6ec54da27aa33d0bf4c0fa12ce4b4cec79b951a4b79f424659efa4b992ebb134c52afe48a7a90d0148afe22ab7e22a3d41496456ee03028c123039b4910945400007030be1600a008100a5f54a486cc41df72410582ce0b5b640915d1b278a519c1800c7d88d93d02148858b47e2212e05aca90b03c2f44f038050c8010fb01c0f0118120282481882f506a20b,
0x102e40b102ac20307f420708150193d6d11d282ca094e222a3a8c23ecf7c6,
0x251eec0f37787da94528ac88da238f04527a81117d79b218636a42ef82eb2308c715d9b702fe4ad930da6ed17202b6d28cf62ed30181e1a6c414213a760c02d3564a4340eb09454000070643703c3c2f44f038050c8be1600a008100b8297d52902c0460480a0920620bd3e905468e7a3b1380b01212728975c0713,
0x50f33b11350a05772df4349804c51913f8b9139128a85f0b0ba8e0228000381804e3ec0703c3c03990d20e0344211a39e0b01212744e798ec80e80a00c0e96,
0x7629d0fe5303cbed5d8bf1b68bf744871a3908d92384ee3f34d00984013a263e6d0f325975825a68e05d496f33017f25d4c21337625f64602046144495b248984575113439c5c116ff5e455670b3a9e456c987275d0c72310e0603c0581e5f26e5c0a00e83e2d2028f136aa1cc2c0140102006852faa5243662a883bee4820b059c16b6c8122ba362345d24f14a33830018fb11b27a042910b168fc4425c0b5952160785e89e0700a19002455c138fb01c0f0118120282481882f506f30c,
0x5117444d0e717045bf177d039db90a913376020461444922601a148800280bd3ea3075e228fb2022640eca,
0x2f31f6a51e9457b0145e4b0a21b4a568ab020041085b1fc2e03408c090141240c417bad0fc1f49,
0x28b0ce023c88e6235d9d4f291b11fca607bd895202b163690c22c723100555f88afa945719c1877c037247d8c40105c55d00d93f502ce854a40b5a21686cb642d1f8884b816b2a4010f0bd4dcb81401d07c5a4051e26c4f038050c95439858028020402c0271f60381e0230240504903105ea0cb,
0x1445d03942a44c02046248984aa2c11e61811cd163918802a81a148070230240504903105ee78ff00a00cebcc,
0xa1e713226a20170a7e6cf4470c5046c97235b0af2f55b02b9f4443d8ada85685962b3908810ac6040bc2999e8e080f8294898289a27e8aea2723a144863918872f8580b034035751c0450000703009c7d80e078668f00e64348380d02f73cd4a1501d0140182c04849cdda273b27980e99]
private def records7 : List Nat := [
0x7629d0fe5303cbed5d8bf1b68bf7448758220fc0c68e423648e13b8fcd340261004e898f9b43cc3c058041608d14f0987bf3761f6e0c0a0310341104002f4607d89900a00c1208a3ae46e1f81f17c37ce716,
0x19d3624474fe5303cfb55d9e6b68a3dbb360d4bbcf90a27259516b25a68e25bccc5889753084cdd85e25f64602046144524256c92261169bf0987459dd22346364f14a2b8ce0c012018245a1113439c46bb2a70b3a9eb31d6acb163bc61caf84ffe2a2a6705c917045bf620f17194460345945206868218bc431c8c438181735904e2a62f8020f016078785e97c9b9702803a0f8b480a3c4d89e0700a192a8730b005004453514b172c2004e3ec072740460bc6,
0x33a6c488e9e2e6079f6aa92ecf35ad6d147ae05d9b06dda97782eefc851382302405018c8d0fc228fb132080058b,
0x133830528064f024234568450ecaf80bc3b33542f2d489d018008973259c96f25d56404e3ede3814062068403bb7587d81d932738118df0060152252,
0x288e94522eff79b76c0e0147b6b3cca9149a30194ab59148aeb18165f5ea5765b4bb181fb1012029235fba890fc228fb132081220b,
0x978689ba2e25e5ce809c7dbc70280c40d080776eb0fb03b264e70231be9120191,
0xa2668baea93a22e7471981a184140107621aa879ba84b2a2de4e193760b03c3c038050c8be1600a008105d4701140001c0c12d24b392de4ba92409c7d82302405018bcc91afdd44bb2758228fb03b2641011,
0x511d291f5e2956b2292c6019d114544ac464316a45dc321b8180781401020260138fb0460480a031799235fba89764eb0451f60764c90,
0x28acf045f594522eeea5de6dd766c0e02d5ea147b6b218f32a56d08c5268c06bb225652ad642e1981ea4148aeb0b762da9fc367040e102a2f24c064370300f4789b1f420a008102f44f038050c84b392de4ba8271f608c09014062f3249bf7512ec9d608a3ec0ecf,
0x1e40fdb5a01b30901bb0181c10c25491e41c1124404822846c8,
0x9f62030d920921530221689e8b5464d46722fa0d5c6c083817205581620fe840680c9eb650594125149f8087f78884c90846c0e01341a147b6b050f32a476149a301b4c52ad64a4340522bad67040e102894540000706437030be1604b992ce4b792ea09c7d80e0780480a11e1cc8380d044284b89fba8975ceb0451f60744cd5,
0x27d880c364824854c0885c6c89e8b49e518a54d4251500c0688413409c7d80e0784780d0445c40f81d1071c8460d,
0x1168197442f9042968a7024220060c0ce4604283b1a6681ee180960000e060138fb01c0f08f0e6034110402e275c0f81d01f20e0710,
0x128f76079bbc3ed4a290460480a0310fcf786,
0xc6c9e227ea515c670600900c122d16559809c7d80e23c7807321a41c069ddb9e07c0e8050062100751,
0x13f11835b060145ceb2521d625cc96725bc97504e3ec0703c0240508f0e6034110402e291afdd44bae758228fb03a2640716,
0x10c006338249a968a32ca461ecc46250193d6d17f45ec020581e1e17c2c23c4daea3808a0000e060fa1050040817a2781c02864261c9732824a0b461496725bc97504e3ec0703c0460480a031798b8a49bf7512eb9cf3ac1147d92,
0x4a3dd81e6ef0a4d289ca552594a456da9e25a4967024051033f77507dc6,
0x2f3147a526ec052af78522944f3866c8c5a31a4b392de4bacdcb81401d07c5a40554398580280204009c7d80e07808c090141240c5e62e2926fdd44bae73ceb11,
0x203048182d067721351fb7460b4d902d60b3c407e36888497c2e017cf6b3d8a9181e301ec559290eb0643703009c7d80e0780480a11e41c11246a890f8070d,
0x7a27a90ad2d86be2da45c92dbcf172dd5522deed60cc4b81700d00d0844424400a0083f2263b10d5168f9b43cdd4436513545741013118744dcbc344cc5cd0f0161e17c2c2ea3808a0000e15fd8e47984128a82e167a8a1fe1d0a2261cbcbd50fb7b3a3c4da709b9702803a0f8b4809d244e6364f14a256c122ba8c9a8ce0c00609168b2acc464494fb2095d25f518f3df4a8d7d1e8950da489d02eaa6c58ef18719c62272218bc3e86765f94e5b916d0c86e0617a2781c0286405004080024e0be6401e453514b172c138fb01c9d011bae73c7d88,
0x34f23268c8929f6412ba4bea31ec82715317c01550e61605d3a07d0cecbf29cb706437028020407be951afa3d12a1b49162c778c38ce3113922da431780c2f44f03805229a8a58b96320271f60393a02375ce787,
0x203048182d06772135032f460b47e2212e05ac300aa55936478bebc0b58b920b380409c7da720460480a0315120449,
0x20cbf217b2d07d884803060674d5460271f64780d0445c44247,
0x36b380a922123019f9590b4eb221766215650d92b41f62120fb01c0f00901403411171289210448b,
0x35a2ac886821b001051e908f316c5269fdf421aa52aa322a43405228643703009c7d80e0780480a09223c78107044777235fba8975a0711,
0x51c332943089630209834354139e041ceec0e9bd752ec08,
0xa22fac20327ad92c250594134a230a8e51c08c090140627d8453a973a7009,
0xa23a523ce9af14abb1564525ee0300c8d7eea24fb1321140787,
0x5d4468519fad156330103080805a9eaa1cc2c014010209c26e5c0a00e83e2d20204e08c09014062eedd681d38c6f4a,
0x30c1fd1616c9510849234a7dea3473859d4f233ae9278a515c670600323368cc90055232b15232f8b1de27be9f425c2c38546ced754f4ce3e8bf1c114310f429c453fd394a8e82dc5d22db5447937398bd26cb81604f0f0500280e074020140b0041f229b532705f3208a596901040321b491000070e8510643710c5e0302e58b9a09c7d80e4e808c5,
0x5046aa60425c342c14284a8822a9503e6e62445dc69f90193d6d8a4564a0b282506291c2e29542a293426bc042cd0fb7143183ffca68b3886d1103860a0f8822a17275eac860386a24388f631872088362f84418938823807c8517aeb8e5b394b50fc7085a442d0a3490fd09bc269098c0ed129c25b451448b43150cf18096128a80c86e0605cb17359a469c3e0581e028122ba8c9aa36094df68193c528ce0c006008245a2cab3048f730b004e3ec0727403a0c4fb08a088a25073f739407ce,
0x51532e14f9b9e8f892aa287b12a2e450158b1ea6d218e88fe42b4b621098020460404c6a8579e00573145c0cd15b78e0434567e50111158d043f2489805a26834442c284288243f550ef81c98b9227a7e882be082e2a4d915917263c291e74d7ace295762ac91a3292f7018051a90f3c602584a2a074288321b818172c5cd469c160780a048aea326a8d9f6819d24f14a338300180209168b2acc04e3ec0727403a0c4fb08a088a250748d7ee718e,
0x288bb8c80c9eb6c51416504a0c52385c52a854525ba8131f7a86a8845c2dd4284f4701f1141152f3fc5d4f80d23560001c3a1440c02c573a49e2946706003004122d16559809c7d80e4e8074189f611411144a0e91afdcd,
0x2e022129c5ac7e17cc80b4882a216a96e885220eca0dda6516837a87437dff838094ce383951a385be9283d0d74a8e80c04b1b49110c5e0303ec0703c4ec08857058090421692907f40b8d,
0x951afa14cef47f854d875781959a220f8c435c4448711ec630e41117c22271043e55d71cb67296a1f8e10b4885a146921fa13784d213184b63f0b874235e50894c252494b65288c04b1b49110c5e030ba2f8580fb01c0f13b02203a2b82c0482105316929041cfd8f,
0x27bdeec2248ca30444aecc06359088c9c44a7a0327ad89ff15368b714165048b925f0a9c523ebc5f3afc52ad65793d93b14963009817f41fca7d0a13a609a35a8d8af8582e8251500001c190dc0c0b962e6b348d387c0b03c02024575193546c129bede1278a519c1800c01048b4595660271f60393a01d0627d845044512838b,
0x4603aca1ad7a241724f688072440c362f84418938821f2aeb8e5b394b50fc7085a442d0a3490fd09bc269098c25b1f8e8180960c86e0607d80e0789c93b0220b01208414c5a5251448824240bd0,
0x13da241ca1a43146031806b2d785c9881b4388c6088be11138821f2aeb8e5b394b50fc7085a442d0a3486ed1bd46fb1c047071c2e506b9d046d4be12f9de07b1783e24f21b02c0511b3180960c86e0605cb17359a469c3e010122ba8c9a82537da064f14a338300180209168b2acc04e3ec0727403a0c4fb08a088a24a,
0xa212e01f89c5ac2d17cc82216882a14a96e8376a20eca0dea6516837d8743809dea383c38385b3928310d74e4e80c04b10c5e0303ec0703c4ec08857058090421692905140b8d,
0x277ac381d338653108838ca30d4487b0e45f271043e55d71cb67296a1f8e10b4885a146921fa13784d213184b63f1d08dc8c04b10c5e0303ec0703c4ec08857058090420a62d2520a28d,
0x9f36ae154954590c288f4407022062ef03e046074e709,
0x1291d0bf2827b83d6c1ff8260381e02215c120fb08a0181f00d13210002ce,
0x734bc3182937882954a11291ca0b406511746fd7c46c4b036922388c608844171c42803a32910786a243d8722f938821f2aeb8ee516c3f2d47085a442d0a3490fd09bc269098c25b1f860258e8218bc0607d80e0789d81101d15c16024108298b49481f61140bdce9323688394,
0x2899a263aa1797792206360580a2383c67a405fd34190dc2538b8224d86e06c31410f9575c7728b61f96a3842d2216851a487e84de13484c612d8c04b0303f0fb01c0f13b02203a2b90d058090420a62d2928a40fb08a05e310b81b673a0457,
0x4a47295515329351b12dfef0050b79cd02c2dcf181b0b6be21103283e208a91c346f696e90b68c00c315e484408d82605730205e11856d0407c1305676a856341260128a80000e0c86e6683e058048da06583c27486806852129c0cde005170d8623d8722f9383a0e231822112087cabae3b945b0fcb51c216910b4285cba326a3490fd09bc269098c25b1f82532b91a7049f64f14a338300180209168b2acc180960605c04e3ec0727403a0c4fb08a05e118a,
0x38b236e8ddf84fb04a69e295464d46715c1802403004122d1655981f234ecd0b9609c7d80e4e8074189f61141109,
0x45d717e7341816f0292ca4d29551b10502cc606c291f88440d153283e208a8321b818129c47b119c46111647d80e0789d81101d15c7810d0580904212714c5a52514844e3ec2292cc5b19480c67a812700e94307c73a0420,
0xa22e80c9eb650594127d84539d368f7c5,
0x1175c5f9cd0605bc318292ca4de20a552844a4701ca054307c7eef786,
0x21505c1320c7e1b140438c85a80e03a7802c04849c964e287c74a6d4b,
0x144dcbc3445d133d50bcbbc91031b02c0511b14735da473c95db2095125369a47244a711ec46746f44610000e0c86e0603e05804048ae8d82537da06583c27493c528ce0c006008245a2cab304599b0dc1f60381e276044074189083ec228232598b6329018cf38aa049c03a50c1f16,
0xbb4523b8c52ab14879a362ba20c3302817058270547975052584cbc1f7a7e1bc0040444218c5b1c47f3348d387c0b008129f84e91742bfb1c8f3085c2cf5143fc8e28e851089043e55d2d96a38469020d570028bf1dca1f82d22168521fa0e13cbd014fb0c04b0b97464d4824c01a050412508e383d1b278a519c570600900c01048b4595660945403009c7d80e4e8074189f61141f49,
0x4f6890728690c5180c60147451d3260460d85f12f810130441885e94e1aa823807c85170336bae396ce52d42e1457f3f1c29e98e16be204362847910be981117f9844110a349929211c59810fd1d89a0d01c0a09e2097a4a11c718096128a81d0a20605cb6691a70f81e028122ba8c9aa367d93c528ce0c006008245a2cab30138fb01c9d00e8313ec2288,
0x47071c2c7019406fb6b86f5e806ed5ce0882c0485a4b106,
0x774441594328b40589d8110480b0b494809705c2b0a,
0x2100f7056c83f3f0222e225889a22a92767abea0577a15bd13d44a196c285aa37a05fd35aa16d271441794d80619085b798c8819b86c1300416ea1106c230202616f6f07c4086b54201af1d30222821f86211e4c94905c0cc05504c160ec4d069ef0540a03814284171604f104a60ccbe1e7abd25078194b78b131e52ad65d4149630089454000070643746d032c0e902c0f014023ac522b4009c1600e078088240580488f09fa03062a2de3bbb4b316dfc9f60380795,
0x6ea380f032295cbf098f2625e88227780c5d804603eec88,
0x51372f0d11744cf542f2ef2440c6c0b0142c17c296ca61299ca8d7d1e82a6ca4fa68a538a91cd861da8b10b54a8aa261d1dd710a0ff03a329107180e1a890f6020723ef50c5369220c86e218bc81bc2748160104a711ec4671184459110be4e05f117a51bd5800003a6c3701382c01c9d8110480482b8189f6114ec03e1c502a1181d1388b607d4,
0x2530a3b6e25d4501c01d1148d7a3b25d03404216a88b938689b937a5e1936e89993634d6a85e5935a55441792b8881800070643740cb023aa25388f623388c222ca376129f843748d1288082ba87f82becd70028b8c42217c9c410f9575c7728b61f96a3842d2216850b966923ae8d38c04b031361b809c7d80e4e81202c2d215c0c4fb08a0f8964e290808ce749c45b03c2095,
0x2546be8533bd1fe15361d5e065668883e310d7111214227b3b439216a5309547401052ddf85d215e4c891413132e4cc9c00a0844cfdd4160a07818d85323c24c794abd414968ef9b49110c5e335e102c02148ad023aa5f271043e55d71dca2d87e5a8e10b4885a142e59a48eb8c04b237ab00dd2344a2020aea1fe0afa34e0001c0c0271f60393a0480b0b48570313ec2283e25938a4202303a27116d3,
0x96ce5b196da5c896e71416f33d16fe5c28278cb1683,
0xa26e88b978685aa26604535aa17967e1c417904cda09c80ad24553d9952b87f2e50366c58a059b85bc0a032e8bef202b2d0121100350c1831c6723d35309460b08f18af22b98ada2b38ac730094540643723ca3a1441f0040b0091b03571a2908eaa37ab00dd2344a2020aea1fe0afa34e0001c0c4d86e0271f60393a03108c121691f61141f0e283a270160f,
0x50b50211179f1137978bc33e11331429ad50bcb10a20bc8266d04e2a9015a495c7b32aa186c3f97286382cd8b1447814dc2de610fdb065c58128a80000e0c86e060160101ab5826c370138fb01c08818846090090fb08a4852203e1c573a4e02b0442184254]
private def records8 : List Nat := [
0x89c135242150c2831c7c23d2f3093e03404216a88b92ba89bd905e192a2899929b4d6a85e5c417936880abd9951fcb946c58a6e16f094540300b009361b809c7d80e0621208a1f611490a4407c38ae749c0560880791,
0x11c9903dad6891528691073283a281c43fa6087caba7038e44256ce50fc169b205ac1678aa188b12a2a8987477d1dd43151eb47a790159680908801812479c60258862f11e51d0a26683e0081abf09ee8d1a05211d546f5601ba4689440415d43fc15f469c000381804e3ec07274062118242d23ec2283e1c50744e0e,
0x1170c5bb16d45c9081c205082f684e44d42,
0x4fc44245a7028c4e2d69a8be641523391d9441c30048ca0183a6c82428016b159c4059cb4bfb2202d175a6d0b511990152d5c2e829ec1382a3e24264354f03108b83ba8509e8e0263cb3f3e22822ba82cd65e7f8ba3ef67c06800038321b8862f11e51d0a20603e0081681bc27486e91a2510105750ff057d72680138fb4ec0889c031090b480e07c41471cc,
0x2490108f6a3e2fb278a519c1806803050121042b250cd77dc923de2e68b968d38040f23aba472c23d88ce23088b2241a7401c3ec138310907d84507c38a114b,
0x27b0e5127550d6e8883b286516831090c325a704ec09c1104812e2b07,
0x27d8dece8218a740fb04e2b8221120342647,
0x51bd590073d10440c43e046074e708,
0x3b11fca6078fb434122440442292187,
0x832fc8115ab47e4121e6e036581843c67409354f1460b00138d04e0c42236808e4247,
0x4b15bd0b1be396ce50fc1691fd2c84b27323201982e0c342a1a8ec098400a00c150342310e1d0a20603c0581e7f1720403b5470cc3087d8270621100e1c420211c8,
0x12c6cb152c851c2c9ccc0ed4103082043487a7104,
0xc6c9e4c0a515c670600900c446554950cc76508f6282c58a7a251500c11e088908230fb0849007,
0x692caa86ca18ec511eb7984451452042c1130464ec047c281cc111210464c6158240dc04e394a,
0xa21bb054c51e97cc80e47b569122acf3434400887f9a20eae044650d863074161c45002826368e22e8234414e1300b3a151702d6885a1b2d907c021d02e0343012c6d2440001c431780c0310881182b0481a00bc7dac67fcef1482370780393b0228f24013,
0x478450c1cf2aea56064530e057142228f9bf7904340e5117d628e330c213008118922622ef810d944dc5a2f0cfc44cf94d50bcbcdafe11b78e2fafe4d4aa6bb0bea9100b684713a8722e044290f00d8226f0c02b00a3a05c0687e0000e0601884604e4206802f1f6ef1bb23790a03cc,
0x1a0910b6c87d80e5764004,
0x1cd318bc3883ed4a110620381180c0f8f786,
0x9ffeda1f6f79223bb55347ac8b8f1c3301110227501c8396084027e4d03e08c7be0f0d,
0xa5c907a41b561c5361e07b18c6e0e41106c5f08831271043e55d2d9c77296a1f8e10b587214695383c0280e04032014020b0740b83f0c04b0300c42205605e3ed6327501c08c9,
0x2607ec4bb1f436d4ed762fda91ef65f5844028101074880fd1d07,
0x42a10aa4acd0af4f510accfc12b4cf57f43502dc6d0610fa45f0a46,
0x23419ff60ab871e0b0870a2789f8227cab11146d07d1f345e0c87,
0x8cfbdc02a20ff9f5286d95c21c79eae1bca42f745cd7d08a249f88a6acc451b41844087d1323ee8e49,
0x91fa7e6c3c470c0846c9212e35bb198090d985,
0x9996662a4865f858a165c60814c29925d83,
0x3e0634b10f82f243a722437a21f2ed22107713468050130800f02c1e1d91309ce34204be6b8dd8c04c20860c49,
0x4be72f85ec400cc5d4794ef38c6147098e5480e8f00c06,
0x36e166a04167e900968a64169790414334d08305c108201d037b1021a4658921109,
0x25ab97065a8cf4911c503a161a5c59663050420806f6301d00890a07,
0x432440e5cbca4a048406088412122711d08,
0x4161434d03bbeae61f44c8fb47100cacc6,
0x13514d19ae0fd98c8d073e8d013534cf30842027b4d83152f86,
0x30f659021e6e467e448191527ca994e64accd4c2456350802a1dda82355c00b5464d4670600311195650ad1887969e5f740041e115a67be296f7b812016c1d8468b82c031202108404f671092c1381e07c1111,
0x116b80a31aa9a90433a600c03401828090821592848b455bba04a6c0020782402d83b08d17058062404210809ece212582703c0f90,
0x27123f2631801106c220c481aad87e3842d300287f908d45c6c13023518086cd4088a8c67491300604d06803050121042b2500030c0103c320ab6fd094d87c5d33243b03805048738ac8a583145c16013a0419e114b,
0xe590f119f02201a467e448191527ca994e64accd4c24572d4f045699eead1887969e5e1081708003c0b60ec230886289,
0x281aad8311f8e106c2d1b8d925d4104856452c2c1402100f47,
0x81ae06ea003e1702f06c92181170d362878d423295d940464ad91b98019e1489,
0x13891f9318c0088361106240d5245b05e3f1c21f05a48be5a9e3e2e99921d90451bac6f51bec7011c1c70b941ae182a2740640700a1e06e7011dc22800619d4265d0f3ea0baa4a866391e129b06102404205c2000f02d83ae715905845c422118463004050,
0xd295a1d422148112ac5609834da46e350b0091ce3d86100a3394ae4c0770a868080352466067a204b1ac8781933e4c7878851e1e822808ea132e2adf90fd0d2a91ad193519c1800c446554950cc723c25360c26518a7b96f005f10dd637a8df63808e0e385ca0d70c1513a0320dcfd33243b038053b845000c30f0879f505d4881202102e10007816c1d738ac82c04445d08cd,
0x4f3d530fad508f9bf797620276b69565faecad0f7bd4a94400b8258d64011dc560e022800619043188beb0ca5c07c4f82439c8e81f86,
0x12310e9240c88504e0f020048330d406,
0x264d9942157855a15a889a15e88aa154888e7b3958e05581720589f2642590ba7a99ea242f90c26d0b741d846d465dcb53ec3089,
0x102cc15913cc4f51828b02,
0x1054c0ad13bc4ed17e8a82,
0x9936650855e156cbb0f45a83,
0x57e9d94e3f84c5d303d76b6aec5700402b523e6ddcf908022afe559043a91017188b80000e0c86e59016133080119ce03e0fc4f88,
0x1b3a3c75936ac89ec581c3bd4760e8e6328f893fce06d183e02818ca9827218998227e0a1947882088090c,
0xd38442140320261835467208a524069e02c20aca076101a0327ade745059413551f02ca1945a07477ae2d59468f73ad674789b1d84f0f0140384d0ed24324087e14db020e12b934e92587c0103c050c04b1b4912202c0fc1038cf61028319520f8618167560be43133044ad1f828651e2083f0467781113,
0x2083c0c087a207242112a461a034244e23b0221043889,
0xc8c4ada49a8fcac8063b4dc37c7c0a02104c1505d9d0cd97555ad5787c0b29f61e4651683c0581d0380a1dea3b1f438b325b169159614a40902eb04af3f249731250a81041413492787c0b03c4a89b4910000712da2272c2538b85ec97be5f2980a5fd9fc260798be020153b2fca775d786698c710507929e301c38ce310328c3512334cc4714d4d8971b87b0e47417c9c10c5e2200c65480e07ce806181602a0bc9c4a4266208d,
0xa91b159c7d0c78bd26c4cd074939145205,
0x33c40829121a08583c08985008c934e34240dc1b638c5,
0x13da241ca1a3a06512e98822865577000038862f0160974ec0c04,
0x22eeeddc12d5ea0c34fa3303,
0x1090065a012b29139b3002078189080740742424e1963ec8,
0x1169807086a1b510a348842b8580b144,
0x4b752dbcb7b298403140244528b27704,
0x12e04b85497e7a2da6282d84b918ca1182444e3b90f86,
0x49634686944700a031046048fb08a380ea48,
0x4fc13d4cf5183b08c7d22f1846d06,
0x4f6702ac2a902e42bd02bc2b33f0484b1f48bc6116e6920c86,
0x444d2b6493f02c494702e493702a6118c27380cc4]
private def records9 : List Nat := [
0x12b1c44702ac93902e494702bc93d3f0526983b08c7d22f184e706,
0x4ad91134159115416124ec4f13ed08c7d22b7320c86,
0x487521bc87b0b142cb8c01e3526b25d04,
0x1018240c16833b909a8197a308f02703e4244,
0x44fd13bc4f5057415f45c3ec2,
0x13bd61c0e99cc58ca622b2441c651180c57048520110112a5508a088,
0x242010856a403d1190f503c854718204340750fc7,
0xa4c2210191942444e87c7785,
0x8cd9005d0509c1504c93cc653c0122270448810f87,
0x578440cf21b254a038ec4e0244940448588,
0x676494d7e303d4e7b0fff4055b4388c608be8092c24508d54808f422f95280e3b13327e0389c20e088070a,
0x22bd8aea2bf8adec70ad28f0abec25182c2630909382305822c4247,
0x8006008a0760049f5286d870a1c79ff627cdd07ccda39b1144c5579021f48e49,
0x4851215c2af0ab485d02c42b50acc0b90af40a90a9d26745e3e8b734969e3086,
0x4de3e44d532ea32228d57770fa460000381d82c9980c04,
0x99ba16e99c617285c6674ac43e4d39985f83,
0x411192010d495446208d85400c39880bf9f81381d71a370240cf02230c8,
0x1408c2c50b2e304085ec7b0c729a43b8d0098400583c1f0108984e04e0e81f84397c0c46,
0x18b8f7551858162cba4788af39dc4c60e91703f7a20c06,
0x27b38552561857a7a88566308da16e68e0dc5,
0x50db07fc38fee037b07e43732f0cacd36907dcd9328e30706,
0x52470e042b50e1c2bd0e3c2a90dec2a10dccda16e9761744,
0x1058503b05641f92b67b82b7c1ff0e0437f436c3871f5095cd93255e6c86,
0x41570584683054fb82b1c1f90dd50e50dec38f4a5efab987d1b484ae6dcc93283aacc8,
0x43810e1d2470e3c2b50dec2bd0dd42a92b1cf673685b9a3cbb83a0d06,
0x95b256f87021bfc250706c03,
0xbd5d124c28568e857796b65c583a08c7702403c3750a07,
0x121448570abc2ad0ad42bd0aa42a332243750dec38f0e1d29d02c40b902ad29b323cacd4a54ca72b9485d4a4484b218485f3d5e5ec271846d0b741f96ad448,
0x1431c8c430c90304e5fccc048078d406,
0x1adad8486fb02338a23450ee31b83101d1980907501e17436c6d48,
0x44fd490d24502dc0b545c30c2,
0x6b6b6121bec08ce288d143bd20c755afd1ca3b8d0e92300746602403c2e85bc6,
0x52a13254ad33d5e5bcbd84f085a89b42dc3088,
0xd6d6c2437d8119c511a287017e083a20955a552952a547e86a094fd2c5b108812340618102f1b13e63c234bcdf6180869f0e502220878a07749084084681341a4cd4c04c2005094689d131d8260f8080780b03c09c1d03f06210c5,
0xf15d8017f6c01875b1b090d88c468821a08382220879188722009c1d0cf1861201e1982e83809,
0x1a70783481cb5076821c2221927c85a01b0aae90d90c0257bfa2e33bb85194a08052034f00b33f040b71c0602591007ec0ad02d41d11e2ac10861846088b19210250644200a0402740d90,
0x13224c8f0dd42a10a8c37b0aa438f0af43850accda16e96a0dc4,
0xf1dca043a7e25622d21b31728c9019f823803a23c558210c308c1116324204a0d819014080420f,
0x5d046645804e478220fb0344246,
0xe5d5e08aa7912764a08584a1928a0a23f293fa34fdf378780e45f0883127095aad87e0b495ba3ee3c0383b3240361486c86012bc5c67770a3294901a787e083f605687c0101402016a380000706437220f7468100816605b8270740c4210c308c1100e4764e84d81287c06c0c8f,
0x2923870215a870e15e871e15386f295c994e09c1d0310846d25e8c308c5b82201c8ec9d09b0250f80d91,
0x10a9cc950af52b30accda16e96e0dc4,
0x966a59fdb85a2cd05a5a0c3316a2174141504c5ab8845c18a13d1f1144bcff4f80d0273c010a3284488071c7,
0x284c828f5059900d83308021741420385420684c3a144190dc8803f3c0868210c308c1c0220d4881220e51d80f877cf,
0xc513d3fc5c18a45ab88c5a89b05a581865a2817e59fd7c59aa15a84bf44f56403305d050983a144881fc5b03a07e1086183c088352201ca374740b,
0x52470e042b50e1c2bd0e3c2a70de4da16e9760cc4,
0x52bbe499888020b8e0af12bd4afb748b0149e4b077a8742891004e0e8188423692f461848078118b70440381f0ef0368530c92,
0x222a92764a092864a2a3f25604422410f91eb35d5a9c71a4b67288eb9f8e13ec2d279462953519c1802403111955254331c8f3082908cf01b0bc0187941e405fe28100595f5bc0a215a84ba133d10083012c251500001c190dd772901e79fc5b10804257eb90e8512200b02086cc5ca32406940a91a4fd312a0410504d490957a042f63d86394771a03e0980f255a011f82380270740fc188c30900f0cc0360650ccb,
0xa58e964a58a653a55294f8849609fc5b108040201fd87e61f6879e95f8e851220a42e53f4c5772a0941041413524255e810bd8f618e51dc3e0980f066268255a0202c2a0270740fc189b497a30c2403c3300d8b,
0x1a612bd408d2cb4b04fe2d8840fec080fcc3cf4afd485ca7e98aee4a1502082826a484abc2c54aa42cb8c10217b1ec31ca690ee0cc4543404c1f0100581e0112ad0fb4742891004e0e81f8313692f461848078660a,
0x1233f2c40361efca0422bc909084e34c50446d0d986,
0x48cfcb100d87bf28108ad9e1145148138e6084e34c50446d03448,
0xa01a467fe596115b0f7cd020bd3c2047a3f61c5017e0619b02325a243ddb15b5a01ce90804257eb93f8260f80802c0f255a4621c3a144886ccb327409c1d03f06230c1e18a0880709,
0x810424f8856cbdd11f0f50a093c88409c1d1c58ca1201e44e8547789,
0x5023f245e023e63ef47c043665993a07e7802145b09062a5f44e10007ca,
0x27e4a04040bc0d0d12d245667ba5ae3305c1504c96ad7ce92516083821f24134141054c2a095ecc5b24fc260f80802c0f255a4621c8f28e851221452cc9d0270740fc189b41861201e18a06e074b,
0x290e8bda20d06a9cb5195706a29a327ec9a0e68099ee8078800853ecc517f9ad3087,
0x268c9fb26a29a0f5c1a031919ef2d1f7a0d0104216c7f197296d8cc170541325ab5f195e05f81866c08ce9021a0838222087c904d05041250969e00260f80802c0f255a7d2308f28e85122009c1d03f06230c2403c3140709,
0x9ed120e50d1d086fa3b21d140b84dd3823ab4f550e61600a058cd24fa6006c5f08831271043e4b65747e705f10b47f1a4b6379f4c86cd18377b25174d487e8ec3228c67038cc4c0180244f4411c785033ed1b00c9b25160838491e021eb459d24595dc1341a5980fd8507e0815a410402962aa0059994f3125b3b24fc96ed14b3274350809668981f0041e03c0500805a816e380c04b11887094540643722009c1d03f0626d25e8c30900f09,
0x445524ec941250c94547e4ac08844821f2aeb8e3f052c5329d2bd3d67d232bccb9487744b50d23348d2b475cd1b7d870180960000e443a48c1020740c4da4bd186120230220f8161024e92ec1508104096e0912,
0x52c5329cfc14af53c0c752e1a610235b3940b14fc70a3016902a305e52a6ac78d3133bf4c30d377812c10c012729a434f5783f8063b83313c8b60e74883402c2103fbca8d43100143c0c080fcf283df4f371a912b263d2bfc50a55fc92d1521a05ca342915fc9fa624a15020a920a32c2a34d47a1aea26a1e7d2b8638e0922047a2324788a0f37a8292c8adb780eb0446789525a610ba451410d14846361b246a824b7c4c1f0100083c0581e0112ad0fb4703e9182310e36922128a80000e1d0a20c86e4401383a07e0c4da4bd1861208,
0x9549534c844af9f41600a058795799703a434109e8ca9034111d84880f8095608404067dcf,
0x6188aa2c02fd2a030caa361a61197c44acb00000e0c86e4401383a19e398210c3034ec24407c01c838c,
0x4d81191a4b452d31301e4ab48c439107f01383a07e0c4618440386288]
private def records10 : List Nat := [
0x52bb4af431d346cd2b34c4d3734f4d43351eb88c8d53348f44487792660cb988020b8e0caf02fd1a030cfa4611004e0e8188423692f4618440381f0230700e46384117696e3192,
0x9de7bf70d2869cd75ece8228a2908c6c25d74c2046162c60810bc5363c287e986084e53489609dc1988a8680803525d27f16c1ce9081fd8101f9879e95fa90b93dd3f4c5772a0bd1044f0500e1343b2107325c63a0c05112c880983e0201e02c0f01402255a1f68270740fc189b497a30c7,
0xa266914ea85e58314433c4e02d5671d43,
0x27c4985abb5b576065a94b85f5882090100110140fd1d07,
0xda9041a4f91e1fff0480b015020022028ac87,
0x1115493b25049432514fb036064e744,
0x947bb03cdde1f025148820440800a07e024f787,
0x6d670152db8f0d177d1594bdc61082090100110200291d43f1f6114048c,
0x941fc46d58c37956668781ed780e47f997da354d9d66c1f0414130440805209802e22c9,
0xab8552c07f8e5c118e30827a2089082040fe7dc9,
0x14b152f5329d2bd3692f65bb9d3ec5b86,
0x367478fe26df913c79b839960ed0f32502115bd34f0867fc43f06c80b814e343f03108e1109c8277564cc9,
0x14aafd0d408a92cc7f22cfc8ad2cd4da4b797a5b86136d88a0788,
0xf707fa9fee2e08b7e6d0fb88a2649c45,
0x6ecb6900188b80d976433cc0fea362263d486829eaa1cc3e84b00502c3c0c6c02804ba8e0228ba0000e9d97e5396e0c86e270189393ef2002202e04e20c8,
0x271211e631f77467f03,
0x34f550a4399f41600a058792f0f006437138868fb84404e8145,
0x6ecb6900188b80d976433cc0f180762ac94875a9eaa1cc3e84b0c58143bc420028049d97e5396e0c86e8719c62272218bc270189393ee1101702790008c8,
0x5901c8a3dea9e6dd0ff3650ca2d209827044209ff3ec1222b08,
0xcecbf1f42a76c462e981f2a5074880892185,
0xa556433ccd4c1e9e7e4c3c35658201e6e2a4c05728c18025bb1f3afd0ab690afa5d202cf1802d681300d97e42f0b44568d02c213ab71836a71842bf184f3b0945406437078be1603e7194b16c426a1e81f8b602c062838213680880e81f9bc07830808c29083248f,
0xa557e910cfd2761182042f4cd4c7cc658db1b319735b2cc96dda09d0d4200a93028d170a1e0979080f9f3afd0ab694c9f825729ea294997960b3de54d02d6da4d8c036480a9b8600b41b24e2867ee1b11f429899707e200b65d96d15a67abfa1a8718577d7d4b1fc856a5865b234421b1a9010237c8080f82608daab08e285188852044984f44951272228927e2299f48c11887094540041e0153420c173f8f76004001da89583c7f8954d32e8866b400001cf56403a144be414b92ecf62622a453d54398580643713809cfb83141c740211c60880e89,
0x96a2911c14102201bd8ca10a258448687409,
0xa5573353068efa1a81a565ad9a625b494c92f8a05af9a425b82445904cd46759b41847709,
0x4b574c5c4e0a8de8408811942244d8687488,
0x898d508c82215690190476468a4064370303240e0461f64782220e4783689,
0xe6c8b9d4d7f17cc85483917002386dfb638b86705026c1d13d8b1680e1de27bec043207c054880880c40b8402722440a07e3ec07e46bfd51e08cf,
0x43730decacd0e3cf510e14611b483e0dc4,
0x23b038c913d8526c12be7010fe3811386c1168252ac1000f9390284fc7,
0x73aaa9133650bc32d3542f2c3a4bc4a0399c41d82510703e028fb0258380c4200221041f80a13229052cc,
0x7e02b6444d07fc2011157b811141f92f0f542f2c991f68391d44,
0x2160d80a25e29098c8730ed3a21a080050221548e81f87,
0x1190463b191463567062f6206259c90c53a00430114643987615c5501029054a2746,
0x14aa2c2aa183e6d4406220c3e00e074e706,
0x570fd8a0011c3a1c8b43c194ab2aadab3a15c07c4b82502222c6,
0x252d94aa530949a533de0546e68fa630f47106d142254abb5b54550c148b16130695265a972a16a490085534cba1c463044866af858031084ec1e8a0e81c09422018018230072c1406102444a91066f13,
0x5aa413803bdee80841101f05620c8b86,
0x132320480474bd0a2d60c4a38cc30840042088100361c48806d48,
0x2646409008e97a145c7030200210440801b0811c48803ec9,
0x52ab99a98333c885d5bc04a25620fc100da427842309b1cd32dc5f8a,
0x24b1d2897ad688518881f81b0327568085,
0x9a42695e3c698e1869bb94d21a7a7706626a19a01a0801444c7608233439a721819e210c7,
0x55c150641001c1a8784b6d0f3261c3c02bca53142f79643e6d58381dc22800619ce3cc75d35a614fb2fe1088,
0x8dc6440dba0370c1869c675ed3524e34611e08806813ac65a24247,
0x638059d9805ae826c85a3f394469d2b7e381191e0880680702702e3ec8,
0x2350a1434dd3834a8c1dd4895101a0880381e0520acac87,
0x95b2226840222af7022283f2914fc089ba64e5e5ea83e8fb2b38ea4c85,
0xd35104d8da1b85f086c5f3a19ef66e0607a4a73b268ebf29c190dc9779f6e09cab0fa0880383e20e2900f09f9f6567290d,
0x66ca6934737220bc8366d07e3ffd6e4d24ab0fa0880383e20e2900f09f8273ecaccc,
0x14057be7b1b4e4931188020b0c94825346ea79b6270951253ea8730b0088039d020e0787dc6,
0x9302345ca31dda0900c44268a9a597086200b500405500287f90fd21008682232401a04e0c51704401c1f02320e2900f0fb0521c4104f,
0x29069ec88e8e47959d0038fb22e0f80c55902312ee723a88a2640bcd,
0x52f9641003a8722e044290f00d8226f0c02b2884409c0900b63a8824080881014013003ca,
0x143c4885d99664e86a100540f01884408e0f02003a07cd408,
0xa4566a999f22002118a97d3505,
0xe698c5e1c41f025088820440800707c018f787,
0x59a6611f5171c240220782b01380e12e9c08,
0xa44e616822424120412032711d07,
0x288eed54d2717be2309a4753ec0447,
0x95b2226840222af7022283f288bfc089ba64ea2535aa431105e51636895202a85a924f6010552622857b4ca4340604d86e0f0bd13c0001c190dc270cc170544e0fb14a0f80b0e920e38a0709,
0x4302b80609a424098d680956cab3acc29c478a11531f60746,
0xa66eb67287e0b47edf20b4048030605704d2d904c60b584aa0b3d351036880abd8988a6c3f66b43305d0509c154d86e0f0bd06437030b92909b1c789b13c12d845e4e0fb20a23c528a987c1f67489,
0x19e0688105e8796223f7c03f371a2384e4235d21b48fc8d34aae98406d2429850108ee3401e38d07d086139de090101ae4cc3686606116e97a0ed0,
0xa6324699a6e4709a7a7e69a8647e9a8f0f571024653c4b47d2304621c201b48771a046b82c08c770241b43311646116e04c0b8b]
private def records11 : List Nat := [
0x1868f178905c93d99a1734724844e801c1107dac60220c42b0970460bca,
0xa22ea2216b0c1fd1616c9510849010889a1ce2e08b7f4d1eb2900ed42e3c717a558cc71c78334b67296a0e492b9f8e1229a2d25d3661c6e1802c1d02e0345d1557e114ee000071905c8c505ca8e8511a485740d70e363012c0c0fb0604e03,
0xd74f971d047296a1f8e11a5d035c38d8c04b0c4801701b26da3f174453b80001c0c0fb0604183,
0x7364586a611b4be11c6fe1c8a417745e53c022fa8f096f0ac8ba52c390d916936fa90622e0364db546429521f85c3a058162fa01946fc2e91e6b98822bce1c6c655770602584a2a000038862f0181f60c02,
0x13d54f57f43503ec308b71b473b0a46,
0x4f811b0ca0b03a050ef53e7f160f804062e780a07e05e101ef022510a3df847a8e8110e,
0x496f25a4975259497d1775161db80a1f673a4c84502f4048c0203a50769f4c,
0x2533951a530be852dbd052a9536526ae8be16104df901841cfc05,
0x3c70a2fca7007e0fb47a4183,
0x511744dd1334c9f543ec6d1ce9321151d46,
0x1441cca5483ab5bfc28e5379290ca47368a957bc0885729054a9f82420e7cefc0a,
0x7fc299c3a2984b4296d94295774292faa431455f15a456f15d457b2a3457f7d18e7a11e951843c247217bd9028f5e64dfcf0288dbc286ca47368a955d17c2c00a3de044fb05727a520a953f04841c1182c24e4c603d0,
0x35d3e5c7411ca5a87e3842d61c9c0a146921fa940894303ed1b1504b2780c0c42430c96e06dc2ef814080f78113ec15c9c02415441c1182c1162283ecf,
0x1299ca612a34a5b7d0a557a0a4b950fbd068a47368a955d17c2c1ef04841c7822745b03071c8,
0x2fd7907e08a1e86cb008d41e0360644005,
0x4ac54a6c44907ec1f93685ba5d9f368e4b86,
0x1113cad72f14bc73eb1c82,
0x85879028bc219af03d1434200138427608147,
0x1264c98b266538d422c000389c3ee868400270848146,
0x572a792bfaa13157317a2c09e0501c080641d0a227016028040a84e3ee0e8188273a408c6,
0x13d2d28f162d1e129b0f38582e88a7701822e7a20e84,
0xb5dd00c085544350a07a34da1f656300110b499df00ab3542608c4c2727230d2a82100551eda3f0a42e0b08018b177e1748f11425000d85d0c31f8297ac55d73b838df9c54f8707d8080300640d85,
0x3ab48c7c892b6e7a6502f9a60ec5,
0x1860e28b0c6300220d8441885c1f817b9e7460544,
0x88d6239a61223c8448103f3a302880c5,
0x13f8b632e484487408178101f06806817cc09920fc4,
0xd251321a22021de90d9c98d780469910a43090ba42b90a2157855a15a857a16d85be1728041e03e02ee34189690808dc1c0360909092024d0885f0f,
0x2a91e1278b8bbe8aca30a221d452320391e0de1d00bd011f60631d4078c211408c9,
0x45e409628c02e3e903b9f483b34bfc3abe3298998c007e73a7da5f9b63860448,
0x142c426050420b0501b0a634c4d2b346c31dfd0d37729a434f4ee0cc4d0100d431a8f37b43f27f27e989505e8823b09e0a01c26876420e60f0160780a0108afcb21e810909404e34da96f1860c5b34e69e2124a,
0x410774810f49e6480989a0a8280b882199284b6ed0c01fcd928a5993a8986a1012a94e94d47ae232354cd237aab6d13a2b6121d42b7b032e6bee28caf02fd1a030cd82112440846023ac178520686811f50a90f016079013ad9f6e36329b52de30c6797f0620bcc,
0x457515bc57b15a457f157d8e04351e11984433765a81119209a51a600d1318481c8161272301921048,
0x782220fd4f010c58b1a1185e4e74521a1b28c3980324bbcc90800bc8,
0x457b15d457f15bd8e15a51e157d840434520d01119209a4c61207205849c3446,
0x14354140202c3c97878022210c62d8e23f8f021a04eeed019c57601f48,
0x6d6641c01cb6e3d85dfcd130554af04bed1073fcc201b062402fea90b8d1bc2016f2eaf0f20b0da488862f09c0f88602401727c7ddf21b4130080a,
0x25a2969698196a279b96af9617070f4f54c4091424573c3fd2d118870e8511d8140680f061a350802a07867b82c3680c65e8c210011c2216e03c0b8b,
0x14d651593d935b1c8ca1040886107c078038244753ec2b04502713025ce,
0x47974e079d2f87a31c87a7011d0c9fd9c45c030d0c1d3a08407cc503e122ce434314614280a,
0x1818c3b095cc41c28c47648e61d81c279368f2ce2ac2080ec9d92c4cc6,
0x51591884a6b18bca7918d4a7fce863b2a16aa1904a8b650ca2d0410223ec30824025800a4a3ac095362b0c,
0x8f2216ea76e17285c63d68f121080f83e1226299c8a05f85f09,
0x20925e67eea68e7e084207c0501d0360447d8240328ea4c8201080a83e8f,
0x1018240c16833aca52acc4f00e82523c3ec4,
0x511dbfb3617745df3ecf7c9d4751249ec6,
0x212bf8488e9e1a883a1c2a91e129e190c5e26a75325e25f548800e45c1e01b378604590c1fc5b10804021232547bfa07255288740b80d0fc7d82439c0282b84103a05e0881014c088ebcd,
0x212bf8488e9e1a883a1c2a91e129e1d4c97b97cc8548430e45c1787806c9a9b78601d02e0fc7d82401415c20817822040530224750fc03cd,
0x4ce54e5d249438d4440022d3336fea90000399e028208178220fc0389e13308ce70a,
0x89ee92182c21c2816e86b871e7ab89da1bc9f655e6d1cdc271f40cc7,
0x11c1321485cad324ed2f54f2c945250f50f40fb08a55eac4da39d8523e88,
0xc48cd434cc1e1a2e380e0900881003c0189c07,
0x5117444d0e716fc5c13ece74da08a4e24c86,
0xa012103840a9e8a79e7b0e4c825ee75148913985a74094e2e3b4971b87d9ce9b405e0380a08a090088410202711d0d,
0x22eedfdb7548801334fa4f03,
0x2030247d8a3afd00d928561c2d1f888480e09008973ad22109f48f01a0883ecb,
0x4084804923212770790a8e304087f0d06,
0x27b44839434c8220e97b8480442600a3de5201f952a76104080b,
0xa5126f6ac7cb999e1f8ef0722fd2f85,
0x1350cd3d351cd37ae0d318c8d2b354cd23379289d58d1b333431d0b6c0c100ca6140420b7c2e5589a4fd1ca0fc778bf1949f65bc6,
0x9a8669e9a8e69bd70698c646959aa66919bc944eac68d999adc6b097fa7be7d2307e981820194cdf1f0280854c3481f8df1de97b2fcbf1943ece749,
0x4d4334f4d4734deb834c63234acd53348cde4a27563e8d1b3335186e3583100c100ca66f8f8140420fc6f8ef17e0e46d46,
0x27b0e5123210d230a78ba1c60614c280840030c7407e3bce70178317bc0381d2704ec050b,
0x29069ec4a78e56426ba5f7642227074094e2e180209cf02f0900c5ef4742700549,
0x4683080c157056416140ecf8d439c5c116fc18a219e27016ab155e9c44]
private def records12 : List Nat := [
0x36844c3508090d9c98d119e01206469915244299a07c5f020048088d407,
0x1169804ccd3452100f80703c034ac917044084158a,
0x11698043dd0131a85aa429043c3e60568c4440581fa440fc1181682f07ceac112b2570121272636a2160e,
0x14aae66a6111f3b8d0102264fb488018124fbd3eb3bbc4a1485b0ba055b2b8d2652b77e02b451372b2d327d5135d030a6140420615a3119e4409c1604a7170020f04c5885e490685a90c1189814869b1a56444b8dc0fc7781682f0620edd5a032700381101a564120e,
0x468944050ff057415f5643ec2,
0x8cd9005d0516623a17170a02204287c7405,
0x2779efdc34a1a735d7b3a00cb8b1dd0c151720b404803060570040c4222b20924245,
0x7ca53158508e04c08a9f0ba02139d0413ed4fdccc72491f9030260a8883b02e0182819830268c1d13e4ae4236213c4fad9d037959111d0e3d3d14c14020581e012e64404205303d0db24fca07001ca0b002401100045b716fc67b308cc299d97e538c5d0621101e2ae01cf7c1107c1047580d271115301e8ca990c6d12,
0x2779f0dbf69d285ecd76e4e808c9ce8989f689f2278815266393005ca553f155315dcae2a006110411d81300c14054181341727ee57210831f12c52c10338cdc27f205884062debd8004800e80ac58008b690c064000003104546578dc070b6e2e48c9a2e08b7f386bceb5653762ce22e077a9400102c0f2203dd0c1515cddf725b4040a33db7d2f0310880f15700e7be0883e0824e4a18ec28f53c288f,
0x2044f885aa6055284ae2c0dc4bcdf2987c420283b021018132b0151c01711483000c501ce3188780070827987143e02203a6d49,
0x2ed1394430c073df368f2c3,
0x9216452922644ea73e44b85524489ece445909644390be9f58780c41a04846ed6c2003802e0bc1f0440649092003649a5f11,
0x2c80e56b3807b2a5b726b27868bbe5048b7e7ada1ce1202009826402c0a07c3ec20807022040228d,
0x1350cd3d351cd37ae0d318c8d2b354cd23d1121d32e4cafe32962d884020c2330fa346e8e461b8d60c402e7183e17608c1c0390823a86d4a,
0xedce00bbe7d98b7e7ada1ce1028310802609700b0280383e1f6046228b,
0xa0c173141538c1334021131e281e065302c0c4dabb277620c5,
0x1ff13790e9e6437cf3354a943c27bc25845dd289f36a98be1c8f06f0e815d04d073f275a1f81781401ee8dcf02209022ce,
0x8d0610182ae0ac80a5623e03,
0x31721b2a30b5301f91b7289e71c98c2403a2101182c0172283ec9,
0x11c8f02faaca9b6acd84c01702222c4,
0x11190c363d4030f8202fc6801702230c4,
0x116937b43648423547a3ec4,
0x4ee690d0408c400986a4096d00f0164902cb0b16304081897638a1f01e42897cda1b338d084110c,
0x4663f242e1a82a10026486d2794209a0a0824a1417487ccb9230cb143ac903234c8a92216662184ca742552c5211cfc10f016079024905e1a0fe2d884020b5b1d0b8b4f64b0d2bbd215068178312fe100e28c20788bc7d1b42dc0d8c,
0x2331f92170d41508013243693ca104d05041250a0ba43e46197287592064699152442996242fd3084aa57a42ca8329ec8e8577961a5ad971690a8780b03c812482f0d07f16c420100d02f0625fc201c51840f1178fa3685b8b,
0x53c23454a486cce42030268060a040090821a8564a12dbc83005c9c6629061982e8284e0a8020f01e3e9182310e1d0a20601897f1f66d66136687c7488,
0x2fe5a09b18d51e080bd26c681d84f1dc14038d21343b1a6e841cc698a4f2695ba468db70df1a7a531f02018a06a18840604ca0ebd55b7456c215bd80041e02c0f0144621c3a1440c7155f1972657f194b1fc5b14e0625fcba03a3743ecdace69e20f0b,
0x27d8dece8032e2c720b40483ec221120344245,
0x4227810a95e0803cbde0b1420514c2c3ca5f004299606e1be3e0189b53b4f1c139c43fa2048,
0x2e3340c5131fd420c4cae381713379c0544d0a6c131d84f0f0060500e3b04d0ed0821073298859a8412ca60f02f0790401602c0f014190dc5340cb0370df1f0ac5d4701145d0b80001c6203136a768402052828607,
0x3384dc8d1ae14f1418b1f4252287479e94aa5a2987789efa7f0c04a1097698096af0095e1f015546e05258916247b985802802031104841de20578f24dfea8f432848b,
0xa3473814b6a44dc530a6178b7d07d0ae0533a4a6bd1dea507f84f0740e1683b328c96e9d3755f1094aa13ee0245891ee6160ba028a12c38546cecac338fa2fc70310f429c450e5394a8b71741b17c2e0c49c0455a2152ab07c050086d2440001c190dc431786214c24fac0dc37c7c0214a12c3ac51c8e19861158601e0de03136a768401c401eeb47,
0x38b23467789efa7d0c38546cecce3e8bf310f429d394a8b71b4910643710c5e2f5674789b13c0e0c80553d54398584e1372e0500745a4041f0310588381181e03a0b87,
0x1b62b6ec0fcf219c98468d8190f1de1174318d406,
0x66051812dd8f9d7e980168fc5b05805e1202303a0781042124e4c68b8a,
0x416140ed40d4064f5b282ca091f47d957ab1114f7c6,
0xa7cacd1e122ef8317380503f3de07477940a704e80bcb,
0x1020102110af099562d814108803f82c140f9b4cb46c29816011d400186062e71d503a01c20c6,
0xa776616c0c61d98821d188e50189ae2041f60281f00861894de3128313ec1201308218527e04a9b41883cb,
0xa03bdd0140880680f912202ac87,
0x3fa39418e9dc9b49a0dc3a45b4a4be5c08185c2cf5143fc3a1445afb7c7c0a02102c05c120131de1846607,
0x14a8922a8086990af139745f0b041cf44e2bb07447486,
0x14b14fc1329d2bd99a98f48cb132bfa432e6304875020f88be648fa3685d86,
0x4d81191a4312d5f52bee094133bc0e8241c58ca09c680c389c05ca,
0x4cafe30cb950fd21d0f86d917cc91f45d86,
0x1af90ad02fd1a030cdd0c38623184,
0x68c9a913d33a600c012128a80601d0fb08c12013a4e07c4708,
0x9f82d2d8d901ae0b5819e0b3817e3ec668c42100445,
0x9f637b3a08678fc050702b0483ec139120345045,
0x107ec0adee12c50804ca702cd2bdd628e330c299a9851053df4f75d2178107409a4043d2af3ba48420d026826100289184e898ec257692f3286cabbe63b28e480b702d6fe47b14082e2a033c0cd162c53d51240d744f40dd0f016078383e918128a81d0a2060888d2ccb296809068402a42600c3468d8118521f609c221082240bc9e13919e0f8a,
0x17caba82051bb5051f148c525189002e117ac327c8f04,
0x1a4a86ca98eca11ec5058b14f5468b92ad26144d11838128a8060888d2ccb2968090521f609c221082240bc9c93c46833ca,
0x1cbabc4dccf25902c570143bc531187031d041db85d99cc59d22d6eda622b2201279bb0651180d564f67523c4d0131776f4f92ba0100003874288321b8862f01806bae8e2be91895df330e16937b42a2a140feaa0050594b3c0d108043e48268283b01e29bf4728ee340408983c6f8f8140420984e058381f6110841405092216282f0281011e83e086058e,
0xa742ae207291eac81c0000703022044560b83ec1780f27c1f81f0c23ec22823048104e70d,
0x52f1461537d768188140fc100091323ec2282408273a6d0c,
0x92496a81085492eae912dedc12d2a2b92caa2ab7c531f028210211341a66c236f057f04c1428a6271d80b03c1c0e8510300d0a0b5f0892312bbe6454281fd5296794008e252044560b8805485c06c6061c2d26f6850fb04e110841405092216282f47a0481f09219410cf,
0xa072d326fabe242658340a43d10341100e02f0281f82003e0844c8fb08a368838f,
0x1571039591e882f0280f823022104e708,
0xe2d591dea301c381d1e16ce194e01ec22efa5ee9bba7a2ed28ba3604016028a2deb1471986101049227a90187c010081c00007030eb4680d0892312bbe6454281d0023688e252044560b83ec0d0442100701780f4609d02001207c1080b9321141191,
0x50ade8884248084cd545b7abecc835a1982e0c342a1a8261000c15145fcd846dbf83c058380000e1d0a20617206b48e58481af84491895df322a66238140e8011c4a4088ac1707d81a0884200e02f01e0f1180402740481f09208405d0,
0xb70ed37d9d1f1975542828bb5e68c97bb282101879261e65168131e0616074155d40a1dea77885c7026230e0cc45131ebb3398b34d7e130f6d31159101766c03288c06ab6a5de1e268098bbbf2144f5d28c2a2cfa9532182617cc828a3522003948c5c0891c75d151e04ae86c110a06de79860159f50a0b874a42d6789bdd000b0086d2440001c190dc4317895b804a25a3ee1f070eb340a42154e3dd66594b40483012c0c1102e0fb04e0682211205e8f47,
0x4b6a5884e3008af92014f64c849e5d26e1be3e05010a329c60810d01e1de0906d48,
0x28fca6fa495e5b55349b59eb2043695f240280aa7b2643d893ca3f6e903560200007110f729166594b40482e18136068a32a104d0507603c1309c0b070971b80d0e8510303ec2211205e1016093886825c3e08c086090d,
0x29b3ccc571a23fab15bb237c056892b689b95968fca88993a6fbaa26bbb55349b59eb21c1188700007030443dd66594b40482539813625c6e1c4630442e1dc6814c280843ec2211205e10160938994d71018971180f8cc1de08c120da0c22dc0455]
private def records13 : List Nat := [
0x14ed43acb8ef5af21c3c99cc582c622b20510e119446034c461a3e1e244d74be16691a76d198882388a94690c74107519d465fd0a672810f140ee92108108d026834098400a04e898eca4a86ca98eca11ec5058b14f5046a83e0f016078040e04a2a074288321b8862f018221d68d148b32ca5a0240684a7303e43336f4220d2e370f6388c608844172ac3c0722f938821f2ae851b147e8014745251f609c221121300bd1e2c12700f8a,
0x14bfc31d99a98fd100b728ee340401aad047e6b6469ed8663b032e638e28caf0f0382310e0000e0602cb0307d827088da00703c0f85fc1d1740846d0ef0253ec0410,
0x30e1deace62cc45643288c070d448cd074cc1942e3a6b29e8bb48fced54d26d6a36a5ca02000070643710c5e3acfe340a41813625c6e1ec7118c110882e558780e45f271043e55d0a3628f8a3a292a042f0f834255a4c08c260a4a3586ca27d00a25da82919a54e3dd66594b40483012c0c110a31a3ee1f0700614c280843ec1381a088448179b43bc0949,
0x30e1deace62cc45643288c070d448cd074cc1942e3a6b29e8bb48fced54d26d67ac87c1c0000710c5e030443acf7599652d0120b80614c280843ec2211205e1016080e2680f04b80c0f82301d1b43bc0451,
0x1570aa469d2a663b28e22a51c56051bca61404203000038c09b12e370f6388c608844172ac3c0722f938821f2ae851b147c51d1494981184c51ac36513e80512ed4148cd2a71eeb32ca5a0241809606088518d1f70f8381487d8270341108902f3687788,
0xa62a9b0fd9ad0cc170541288496122846a11e835a472c2409c46304422410f957428d8a3e28e8a4a2e020956930230982928d61b289f4028976a0a4669538f7599652d0120c04b0304428c68fb87c1c0fb04e0682211205e7487,
0x157160469db8661be8e0aa298f8e310b51414731080c099475a58b62100804146b388c608844821f24baba370c0146c36b5051d147d44f148c525518c1a172800580003944b47dc3e0e0d2a71eeb32ca5a02418096060881f609c0d0442240bc6,
0xa34eae330b047055371c6216a0001c0c0185337c7c0a021180971b94b16c420fb04e7783e1383786d47,
0x73a76aaa3e0594328b4cb83aaf0ef53cb160b2b258014180d5cbc1311868aacd1ec8911f94ab1840559a469e2ce21b466218283e208e22a0f8040e000038321b818030a6140423012e3709251e47d827088a124428f3bc1f09c00c378040c,
0x9eb2985a1a04e111608400227dc7,
0x8c07594358b44877ab341d330650b8e9aca7a2ed23f21f0700001c0c018530a0210fb088a11479de0f80381e00c0746d09908a3ec088f,
0xa41e0a241a8d3840a3f88f623388c222ca8fbb5534a3da8f2490081c1813625c6e0fb04e1114248851e7783e1385821009f80c1186f0f,
0x666447d36729850108ee341c69de078101ae03e0fd330cc04836830a13c212dc0ed0,
0x14aae66a613dd179020b2c3a10e9d4830c771ef43500e6ff4c30107748b5b0e4dca69010f49e546548fcee921083409a10028898ec480f564111c321aa331201040c2021481ab0f03d8722f938821f2220ef43336bae3944f5b3944decfc3fa45a4bb0e370c0a003c0788c438742892b70091f70f83875a34520d242a9c7baccb29680906025888bd8fb17421c671889c9477218bc0600c9f25e3e0501087d827034110891de0f84e08,
0x9e4162f00a3c1f40081c064370303ec138449108145,
0x5644dcd5c2d6c8049e5564f65013bd000038742880c2985010816108280aecef1c647a1001e2b48541f8da03e0900886116e3ec0594,
0x2ab1015a2b94a2c84b1818530a0213d13bc0503f03e044e707,
0x1515f36405d013189002e018908280aec4113e47aad0090920fc6d02439d3ecead0,
0x54890c741075815c25948025a55625bd48d0e00c29850109002e0505ebabe140fea94b3ca0148b18800038181f6420a02bb3bc7189f23d0242483f1b407c1206e18e0447d92,
0x2ae100b02ad972146a47d787904016000070300614c28084751483ec84140576778e313e47a048492023680f8240dc31c8611,
0x14c7d48f11b7e4d4aecb69764275311051491fd1ca043cee921083409a100284ab6263b120351a2e0083c078040e0321b8180327c978f814042189002e036cf0f06f0ea11c4a40894872b30e16937b1f609c2210828090a442bb03eff5479de2728f4090923680e92,
0x298f88dbf26a5765b4bb213a988828100081c064370303ec2248803eff5479390281004887e3fc08cd,
0x537dcdafef9352bb2da5d92134c46548449100502013a1241f8da39d3ec838c,
0x4603ac952c5ad63bd5c00eb6e3285df4bdd3d176b36bf857044508a3c410140804e8090920fc088da39d3ec05d0,
0x39d3b55525eeca1945a07477ae2d590c06b02a4ae5ac40380ab6dc8098bbaa4c87c1c018530a02175c281fd5296794029160001c0c0fb088420a0284576a3cef01447a1009d0121241f8111b407c7d93,
0x10b0f2052bc4c472e5d960b695cbb080d4956f910a311b549b1304626149301000038321b81845141e0e00c2985010aa452544713a8a40894872b0f06f30e16937b400b8188361f609c22108280a112148857607dfea8f3bc4e51e8121246d12,
0x10a0ec269203421464b562e2480842a480571d2581b8527549511c4ea29022a98be64072af8f0140dbc2b3ea14170e9485acf137b40144f188b80da800081e0e0000387428818521c0c299be9f25e3e0501087d827088420a009850890a442c357607dfea8f3bc4e50,
0x4227087422de3844513d6ce50224decfc3185a38b0e5214c0527e804adc02512d1f70f83875a343490aa71ee18096222f63ec5d02a35f47a254369228719c6227251dc862f018521d48b32ca5a0241f609c0d0442247786,
0x13f93612d9315210920213375b3943f05ac38c08292bf13972058381d0a2060660b82a1f609c22108038aeca51d241c4e0a,
0x2990a6765699d47abf05ea2ac527a1a85e899aa1826044912a6360408c561244c61d170b59e26f680289e5c06ca51a8c29ee28407d99434dad6543352495f85d0509c1504ca50e91cb290e5c1a28b434f57b31d141f628f3fce8308a3b84a2125a1469048b4e046aa4340b9468f709036659411ead0a25848445000b03c3012c251500001c3a1440c256e010703ec1381a0884485,
0x533b3d44f57e0bd45593354304c020462489813a0a1982e0a8ea290220403a5100e320275a05e138d083a0ecc,
0x256c889a10088abdc088a0fca22e4b1d295a2ac99a82004108856f44a53fc089ba64faa2256236a427f608e2756b5a85fc52690586de840045cb27b2f534c9c6a57e93da90d02e424082c0f0080001c3a144190dc0c15ce9278a519c1800ca528041c0c4805485c09d050cc170554157c0b382d63ec1381a0884f8e91fd1fc0709,
0x53d92c3527b2ccc160e074288181f61102444e0800f21501d38d100a,
0x556ad080a51a6258dd4138660b82a0411c330c27a20680a1d2388e706,
0xdd96d6a4bb7c87c488da3608e2161480a04498aa7229859eaaa56a38661840200007064370305740c9e2946706003294a01070312005c054270fb04e0682213e3a47f4da03a1845b8e3421064710f,
0x143b50ef4aae66a60cf34b6cfa46018138660b82ad99664e86a100540f0381f6110201d20786d01d0471845ba13c219845fce,
0xa6e6ea26169c6844521d41d98772171877eb10f8a5899727f16c42010a579eafe86a0598a9560200007030573a49e2946706003294a012005c09c33504657d7c0b382d61d5b8cc520c170553f4c4a8104140680f6c9452cc9d0d4200a81e070a548fb04e0682213e3a47f47f03a08e718b,
0xccc915a76667bcb56e034a59ec9454fcb34c49d2a035104200502a0693028d170780f094540300915d1b278a519c1800ca528041c09c334d086cb8ca54b64c520c170543ec1381a0884f8e91fd2000e89,
0x105d417f146c185147c52314951784020e8f04,
0x199922b4ecccf796adc06818138669a1060b82a1a8401503c0e07d8443a46d06116e08e71c8,
0x4f891b0200b0145d8b0b69ccbb2a8d4a9e4713733314ad308b310214ab010380000e0c86e06062400b87198a4182e0a87d81a0881224a44e27c7481e42a03a6f46116e8fc7190,
0x15d8f89b6930d4c1eecd48ea290224c2d37343cfa82cc4bab712bf0694bb058041d0a20c86e060ae819d24f14a338300194a500838189002e04e19a68a0abe059c16b7194a96c98a4182e0a89252d47d8270341109f1d22727f4800c22dd1f8c,
0x4a411c42211b530b43409c221fd02e7dc6,
0xeb5f6690857f2c04271aa56ba87aa9ea7f015a289b95969938906a5fea97f17d7f2297a020700001c0c0c552170270cce32952d93148305c15124a5a8fb04e0682213e3a44e4fe9001845b8b,
0x216d910616ff80172e34b10982f246f8f618e51c87724366808035274b3515b229820678784621c0c15c468a78a519c1800ca528041c046280170c04a486c8d2bd702ce0b5d04a54b64920a22a5a8fb04e0682213e3a44e55d9fd200308b,
0x8bcb163de06198d394721dc90d9a0e34138486ec100bb83e6b86609,
0x480571307558fe1d49013ee0ea07eca402b42208052c54c2c0b3329d2ff4af67699a985f90f348ad4eea0cf7dc25a5b8baf9868028040000e0c86e0612b75813c528ce0c0065294020e04e1982e0abe4d99664e87d827034110a01d2272aecfeab43682fc6084607c058c516e47a6054,
0x2ae0d840040162ac0a2026581d4e6149540454f2616020700001c0c0fb04e110843bc280aecfeab403a1181f01647a7dcf,
0x52ff99a984d5d4ad3783bf4a243b9d583b3138660b82a0eac2e3589e881a028748da03e994628b717e3ec1f8c,
0xa5ff3353091599ef6e3a804271a610452d1985248c8e1d4a65a9922f298e0200007256eb004623109c334d04aef991575c0b382d6e33148305c1512405a816e1a199bb2514b327435080a629107c17a88609823275a14104a84c53f29860f46c090945413092296a80170468a78a519c5706003294a01118870301e070a54b64560fb04e0682213e3a44e55d80f2008f4b,
0x1411aa9814cd130464eb4340a082542629f94c32614b552a5b20784a2a018048ae8d93c528ce0c0065294020e0ac1f609c0d04427c7489cabb01e400a,
0x2598a6e699ba95a0001c0c0c480170274143305c150fb0341109f1d22046d0fb0c22dc710b,
0x2521d4112426a43ce8312005c0fb04e1109f1fd41d1d07,
0x752bb0eab68a45d82247ed38d521a0010380000e06062400b8138660b82a1f609c220482284f8e91fd8fc070a,
0x2a15a18a7848e42f7b208b79d4520449c6ba89be98273853d6738c605a9aaa69cdcb8550503991e0745826c5a0284f404100388eba1fbf21a42f2f1ca27a213ca26f67e0b4a679e0de1594007c050083012c0001c0c256e0915cfb278a519c1800ca528041c0c480170270ccc520c170543ec1381a0884f8e913957603c9,
0x4842d80842bcfe52b5d4118537d116670a7ace7194d353544670000e060ae528ce0c0065294020e062629060b82aaa1cc2c07d8270341109f1d201d1f9071421347f4c,
0x62c50f61852b544751e881a0287480720e0f8e708,
0x256c889a10088abdc088a0fca22ff0226e993ea8e763a9b43ec4c85,
0xcecbf1fc2a76e0b77cc340bc81461d27a495ed30658997296dac5e0635b31c8b35a09d0d4200a8a23878050081c1f48c11887064370305746c9e29467060270cc170543ec13844238100e935c0461f1b44d60746d00893306e0f91,
0x14097d0468ad33613211190991314df0de438f436c941112e684182e0a80ed44ac321b818050200101e0e07d827088470201d26b808c3e39b6d12226b4330746d0320112667d14,
0xa04a8d6a06c1eae232132264d08305c1501db2a4221d241c1f2440d08660e8da0640660fcd,
0x33b2fc7f0a9db82ddf30d02f20518749e925ff33196265ca5b6b17818d6cc722cd68274350802a288ea71992249d88aaa70b05154301cea61316216a42124a1e810f5225699ba4f655600a42e4fe215ed313061e02c0f0147d2304621c0001c3a144190dc0c15d1b3a49e2946706003294a0109d050cc17054441f1c0a040020707118c4a292863ec1381a088100e900e20408cfe39d8eaec0d,
0xa6fb3853d6738cd029cac520c17055543985802810009372e0500745a4041f0703ec1381a088100e900e20408ca11fc73b1d4d,
0x150ad0c53a072642d6548f63c5d20d4f45da9c29eb3818aa1cc2c014080049b9702803a2d2020f8381f609c0727e0465083e39d368074a]
private def records14 : List Nat := [
0x6763e857ed894edc16ef9868952111074883086046,
0x4cb932bd2dbf4b004bfd4e93e9180604e1982e0a87d8273a40393f0232841f1ce98a3ec5fcb84b797a6d10,
0x2d33405538c85a89c333148305c153d10347480707c3786d47,
0x2a76ccd4c7487e4c60810bcb17818d1c9683f8a74a9de9c89241c1188700007030270cc170543ec1381a088100e900e4fcd70119420f8e741f18a3006f11,
0x57250aedc4afc1a0214f153af665993a1a84015260411aa130463611a308be1330be7471ec6d112b484d1fbbca74539d4db388c653666e5c0a08f03a4d8b40509e808200711d743f4883f90d27038e513d109e5137b3f05ac394d7a003e0f0160780a010602584a2a00003874288321b8184adc122ba367d93c528ce0c0065294020e062400b813a684182e0a87d8270341109f1d2272aec8,
0x2105f24347f7c3488d2634b8d3234fa9e69f98fb04e0682213e3a44e47,
0xc70cc0d1e8d38d268eb8d32850d3e9f98c04b0300915cfb278a519c18180971b83ec1391c270ae85,
0x1536ce24f44c69c14d99ba9e5c2a8282ce719cc8f05c70e94a32c136660b40509e469e020801c475d0fdf90d2e3944fe5137b3f05ac394f74b8dc3014f5629060b82aa003e02804180960000e0612b7048ae7d93c528ce0c0065294020e0621f609c0d04427c7486,
0xa556976ccd4c2046162a553182042f63d86394d21dc91f9a0200d418687c61eefa1a807ae94f87929728f26e0781c0181e78f849073a7f16c42010084f92f1f0280843ec138480807781f9d11004e09,
0x52f53fc544d4a18bb13218b2da2b4d2a5d8f572a91fb4b9da64e3548682cef4350da129f519792078000387428862133e4bd38ee50fc3f8b62123c4d89e0710fd02bbe53ed7c2c0140811d734944fa01f6180960103e94ab492020109f25e3e050109aa4ded049800c128a8062364f14a338120994f9059002e0ae0c0065294020e07d8270341109f00e20c0f08,
0xa90a15a2568a288c2c69b0801a34a7e8281023ae261a428fb54a278a4a9bdd000f0083012c190dcfb209300181329f20b094540311b278a519c0915c1800ca528041c0fb04e0682213e01c4187,
0x1e4820bef816753dc16ba0b0e6c85a53fd2b70194a5008381f609c0d04427c0386,
0x28a1af975160700284e1914101377f02086a45a26ec1264faa0081c00007030b011a2060214723866184041253e4bc7c0a0210fb04e068120143bc0ec991f63691d4b,
0x20a040a69a5e2a81eb08e51ca5fdfc665e86127b20457c4902cf1702d686cb64020c4805485c24f2e90e85128d30018251500c46c9e294670245706003294a0114d3e4bc7c0a02104ca7c82c1c158a808fb04e0682213e0784007,
0x52ab4bb666a610230b152a98c10217b1ec31ca690ee48fcd01006a0c343e30f757c0fa4b00f5fd0d4039d4ab4140f24aef210920814654f6408475ef40407c34b8e6a944fe5137b3f05a5416800f004180964addf6400b849e5d21d0a2412600304a2a0188d93c528ce048ae0c0065294020f3e7c978f8140420994f9058381f609c0d04427c0f06,
0xa90895a8560a228a100b1a2323ae801898690a3ed5289e292e786c4a48d0a0aa83a09300181329f34002c0f0083012c25150190dc0c256e0915d1b3ec9e2946706003294a010703ec1381a0884f85,
0x52f54c85442b4e183d5e2c42652a2b00ed2a82244ada64e35486801e01000038321b97c2c1ea49e5d21d0a20f3d2ad3f8b62104408b42271474525cf22e51a608d93c087540f248080427c978f814042048ae528ce0c00652952b7008380304a2a01854247d827034111071de07f09e109b43ec070c,
0x18b12a2b0aa08a1869938d511d44bd53212b4cf574a2d50b51f4441abc22d089c51de30525a58fef4350afb3c0874b64a7d2d54ab62e503c84248080404c0108c43800038742892b7040dd254257c2c1469800c128a8062364f14a338122b8300194a5008389f25e3e0501087d827034111071de0780fc8,
0x27be951a52abe8522bd0a1594972a219e3f0141c1b4910303ec13a0e0465045,
0xa08d54c0a86818251500c0245746c9e29467060971b9c00a2e9a18b58729ee03294a6006ca87aa1295b8041c0fb04e0682220e0467787,
0x1431542b1c8f353d8fb5483520f388c6089a64e35d44f45c662801541a700b94a31382a09951151f4be1106af4e022d089d6ca68fc171e3816821d6630e4ba6c4d0d1a753dcdc30036543e6e5c0a00e8b4072021903e0580a01000038184adc065294020e15095f0b01f609c0d04441c08c6,
0x2955ccd4c26ae6f27d6944ac53f0bd316c9f32a1456cc412cc142741a0d530080826aca62b544b38208cfa87a571a484945856ea25f0c15a3f0288ea15968dfb04993ed54d0780b03c02118871b4910945446c468af94f550e33148305c154d86e26f666691067b558780e45f27086287daa1f6eb71c46304422410f9575c77287e0bc69ebda8e10b5871801b219e052a1285256e6923aea89824fb278a519c5706003294a010703012c245891ee61604d0dd4701145d00007030270fb04e0682220e3a40f00e81f05c044b,
0x61a43862447559a0f8381f609c22048044074fb00e0189d0a,
0x33f2557316c8a8514412cc144cd4c2741a24569f58d5301aa667cac5e86a0202086f0bc598a98ad5272e92266e08254a1e955d934ca23a83427a2a8aed54d0b8f1c330a8bd58781ec3917c9c410f91106666d75c77296a26f67e3842d0bc73661c9eb9b86006c862a19e1f0780f0144621c251500001c95bc6c468aa12be1a48523aea89824fb278a519c5706003294a010703012c0c09d0553d543985838cc520c170543ec1381a088838e903c03a07c9,
0x67e4c0e62d9150a288299a985982822cd3574e83422ac6a9813eb10104588b3b5315aa3785e4cdc104e5d2450f52aec8682a8ba6990f3511d40f01e2310e128a80000e8d88d15f0b013a0a7198a4182e0aba84decccd220e087cabae3b943f05e34f5ed47085ac390a4adcd2475d513049f64f14a338ae0c0065294020e060258181f609c0d04441c7480e81e01ce70a,
0x164876e981cf889e0d9363723c9b2cea693d1171e386611d5028381f609c9f83c03a7d8da00e73a228a,
0x31c6d4cc558a8b9e07b0e5d56e8ca1681d140b84dd382a3aa8d97c9c410f9575c77296a1f8e10b42f1e1c9eb87c95baa12692148ebaa26093ec9e2946715c1800ca528041c0c04b0314f550e6160e33148305c152a323ec1381a088838e903c03a0389,
0x160a74494f62278fa1072761d97e6494e43cfa65b8baf887e0d8c0547fa8dc151971a9e028380c86e0615095f2a8730b01398a4182e0a87d827034111071d20780748,
0x19d8fa15fb6253b705b90cf1f80a0e0321b8181f609c2220e9105046,
0x84a2125a94612286c11eaa4611aa9095baa128523aea89824fb278a519c5706003294a010703012c0c0fb04e0682220e3a40707,
0x1279253072761d97e609925390f39d3a6ea3705b8ba548fe2433c7e0d8dc4b952171a9e54958a4182e1382a028380c86e0615095f2a8730b01f609c0d04441c7486,
0x28d1ce052dcdc530e2cb814ce77a941fe01a0882000e9f603d235fea8f264288b,
0x2de27fa78304391fc87997c5b255a9c10849045a04044e080a3ad50a4a0b043e0c41381a27e2001123f1047180e9f6798eca3a9321308f11,
0x29c17ca818e4a149e0043784961d170b59e26f6a95f55ba3285a074a94a4a64f0390e151b3b0ecce3e8bf324c43d0a718273a74dd46e1394a8b7174a91fc48678fc1f0146d244190dc4317895baa12be2148ebbec3012ca3209300945446c0915d3e4bc7c100ae14c280840604ca9382ca8980007030b0278a519c1800ca528041c53d54398580fb04e0682220e03a5047,
0x5aa4ded50d1692ec38dc3012b74291d7544df6180964126003026549c16128a8062364f14a338122b8300194a5008381f609c0d04441c4e06,
0x2a42a5aa9186ca97aa123ec1381a0888385,
0x1da9daab13593c0f68a87247e50b58610892f8fe8b0444e0b64aa08210927c808ae810e39aae52d44decfc7085a178f0e4f5c020e06025800038181f606822108090b4811082586aed0204647ee94101c61300392,
0x176948b508c1002092cd94bf503ca27ef2a64bdf602f9903a930f1c844290f0089bc2b1533143aa3f0c42dd0266502a328b40b8aa4103a1995c980ef5d68f37c5b48fcab21205fc7583e058da4892b78db46583ec1b0d24291d7080127d93c528ce2b8300194a50086025b96781783c82c05153101060122b50cf02838560e0228ba0000e15fd8e47984128a88719c62272218bccb21e812781f88c438181f609c0d0442820706,
0x277ae2c1d564656bc97ba7a2ed66d5317cc8088751482b822022104a19479324046d1ce9f602e258d,
0x53d1d7a70aca6ec59703bd4a00e8b465374ea87254dc961a510a3ad148b5590a90400824a2e20146572603f0c0c0f838128a80000e060443a8a41f609c22058090939de022104a192ca8f03a4c9010914687792,
0x14c175e9c2b29bb165c0ef52803a4c3f60ef0a2711b448371b4862b5a418660b82a099539cf0525147422708b44713a844290f0089bc2b03e058383692206396087c7d8270884202c04849cff9de13f41a0884120450c9654781d26403d4,
0x14c175e9c2b29bb165c0ef52802228651e074991b43ee2888,
0x4f61cb34eaaf0dd0ff3650ca2d03a54f718e20a0f3d6448371b4862b5a418660f83836922063961f609c223fe41a0884120450ca3c0e93201c101608970f87392,
0x7aadd1533650ca2d0fc3412602a95c030260a82e54fce231822110be4e022d089c21fb51c216b0e428d2475c5e34f5df61809654ec57f6391e6104a2a15098d8ae0492b7b3a3c4d89e0707664ba6f895358719c622721f8862f0601433c0a781783cbecd18161b02c0801454c4040000e061604f14a338300194a5008381f609c0d0442822b06,
0xa7a3af4e1594dd8b2e077a9401d2a82984a3f29512404239e900954642b87e1a4f20604c1505ca9f9c4635e81117dc70889c7296a045a7e3841138b42f1e1c9ebaa7610fd9ca9ac789b13c0e4382bf8ecce31cc93108f74c300ce4c27c48678fc1f02c0509454000070e85110c5e256f1b68cb03a4a84fd8361a48523ae10024fb278a519c5706003294a010c04b030f02f0790580a2a62020703ec1381a0885045,
0x146f4926080851967c9792013e0c81412791080c0982a0b866d6b48120ce2a6947d31a200891034d7444821f2bd2bae3b94b50fc7085a178d2e9b30e4f5cdc30036550f967810a34978475cf21b0200b3ec0515315425d2582067d93c528ae338300480652952b70081601038180960000e1d0a20c86e0607d8270341104,
0x75a19bec0b90af0a8263f0da00211cf42d582d211f9120ce2a6930931a200891034d74444aa082626c7c846372ba0404c0db8e6a944f5b394b5137b3f1c216b0ea00160e000038321b9049804a2a018e584a71f6068230580441206810828093a4a2c3576964413a54080392,
0xb404c7b8c4cab144cda0c3313421709c1504dd41f867de810854b044b1d295a2ac265fc23688df21244c6a57545d7625e270679522016d08e275114a27970221485d06c11241260158aa3d000b23ca3a144086822324519357c5d33243b11a2e928c6921487ebec3012c2bc8ae62b68ace2b1cc11b09454024bb1f12841350306437154402b81a050412500f0c80e13cbd0140001c0c2c09e29467060030482b2a8a010703ec1381a1048105,
0x2990a5ea5699eafe86a0e74fb1b41850a45,
0x5901cad6ea952dd1107650ca2d152827044121480914fc2b08,
0x6709b9da5c1385283fca7aa8730b03c116c2444e41c71dce81d368288a,
0x14f453d5cd85dda98be1c85dfeab6edd1c065154d2d03a553dc6629060ba9e0a9a0750264354fc30f816218bc47947428864f09d215e457315b4567158e608d93c528ce0c04a2a1082681201824158020d0282092807aea3808a2e85c0000e062a8730b00502c3c978780043c1bc189002e036303e2e99921d81c2797a028381f609c22a0501e71c6,
0x14aafd0d4266a60b0d447d3df4f64ee49e523f3405e098404cf44e89938fe0846b404c4734714293304013083fb0203f35547d45590c132beeb846140d2424898fa85058ba52cf047940144f188b80d8c0a003c0587428810d044648a326af8ba6648760facd1b7494698236128a84209a3490a43f5f60486025880570340a0824a01e1901c2797a02800039604f14a33830018241580211f4d47ae2329685c3e9180617c2c0140b0f25e1e0010381f609c2288240a03c6,
0x1ab0f0da8728e3aa66374669944764b40e954f5475c6629060b82a098fc3020842d8fe1184459680be4e3d0f34e35384ab6082612e7c846372ba0404c0db8e6a944f5b394b5137b3f1c2168467c39553ea048b123dcc5f0b00502c3c9782e9e017047b5526800f816010000391e51d0a219010d044648a326af8ba664876f09d2410d24290fd7d81c2797a0286025857915cc56d159c563982364f14a33830128a8061082681201824158020d0282092855141e0e07d8270342084,
0x1daa385476ac6612e3c19a370c01c91d90d8be189380601219108268282092807be2e99921d81c2797a029f6f093c528ce0c0060905600838eab74650b41f609c229f63680b9ce81d158054a,
0x1ae9f2e3a085b394b50fc7087dac30284184,
0x7364f445dd177f6e4f56a6700be5534722e13a93c036263ea6f0c08ba52c390d9169559555faadd1942d03a553da07510af0683e0000e218bc47947428864a326af8ba664876f09d251a608d84a2a108268340a0824a01e3490a43f5f64f14a3383004806090560081c2797a55140a18096060140b06c0102610850299555058381f609c0d1f636871c6,
0xd4d9b17c9e88e42ee8bbfd56dc9eaee8e0328aa6968a9413822090a40fb1b40282442013c73a2b0d,
0x9e0775131e7075045218a5d0e4a0597cd0148b534e19b07c6d2440001c322104d050412500f028160d8aaa809e61e0de61c854540b382d6d90b4aac9a487ebec9e294090384f2f4050c04b031464d467060030482b2a8a010703ec1381a0281f84d01775a22c9,
0xec1de2706514a7a2ed2abe4ba92de4b492cb7f028160d8025488e198614dcb81401d2abaa56810492ab6130842814caaa82c0001c5c06c607c5d33243b2753f54a44c45c86ca8d3046c251501a1e0de61c2d2ab2695193521487ebec090c04b7849e29467060030482b00484134141049403c320384f2f4aa2814431780c07c1c0fb04e068fb1b402805c7,
0x19c1a0769a64e04807036055b6eef10131774a2755866e5c0a00e955d470cc52b4c213144f2e0081193a9eb8f00d892263ea059dbc3022e94816bc390d96c85a5566800f800038862f06404341119228c9abe2e99921dbc251a608d84a2a108268340a0824a01e3490a43f5f64f14a3383004806090560081c2797a55140a180960604e09842140a60597c2c0140b06c5554040e155b1f609c0d1f63680506,
0xdd47819c04c7915d41748629d0391e1566d51543116287a1f000070300a05836008130842814c0b0703ec1388312e038e287c116ec09,
0x6386636a66aac890f03d872868e8437d5570e8a05c26e9c1a055943e5554be4e12e3711f93f8b62100804155b19000038981184c6a937b16b0e30036189563f8ba6648764290fd7d81c2797a0286025a8c9a904982364f14a33830128a806108048060905600810d044648268340a0824a1545078381f609c0d1f636822c6,
0xa7a34d0b8f1c3308f9aace8fc9fc5b1084c01023020263549bd8b4974d9871b86006c312ac6aad800070c8086822324519357c5d33243b2093046c25150841341a050412500f21487ebec9e294670600900c120ac010384f2f4aa28141c0c04b0303ec1381a3ec6d05]
private def records15 : List Nat := [
0x16a8104dec081694efc3800038181f60688423f576748da9c60f8038a,
0x18b892cf008513d0a90d822300ac55afac2010af69938d681c6a000003a8c9abe2e99921d946412608d84a2a108268340a0824a01e3490a43f5f64f14a3383004806090560081c2797a55140a180960604e5f0b00502c1b004629060b82a09842140a65554160e07d8270346d44,
0x249011170219e2aca27a1461b04460159400fb2105011bac33ee811d69c60fc03cb,
0xa612a1e84408088d52ab29bd8b5872ade7f8a15e40154d021229c7d3cab4aadb54398be09c5804c0a084160a03614caaaa1469208a321fb303ed1b7c49e519d329535324672103b0c8180244d0680e00c1413c12104bd0ac942a8a0102c0f014020703012c251500001c0c0fb04e0683,
0xc4093e8887ac86caacda8a2786437030321cdf174cc90ec0e0f0053c0bc40d97578790580a2e8ab88081c0a46a5b8a3a292d003ec139f7478b0c5,
0x929a50792a3c45918c12bb9a1fe27b6a4aa6dd8e05b43578d6eab9edc2eefc828d8a3a28f8a4b4010c5e3c0bc36de15e07f9e8c65074503881f1b4912ec7c4c0d97578790c8730ec0e0f0050d816028ba2ae202070190dc0c0fb04e038fb9c60f88f07,
0x31036828197c3f50a0b29678aba9fc5b108045005f3bd87c4c0d97578790c8730ec0e0f0050d816028ba2ae202070190dc0c0fb04e038e29f72107187,
0x572b312bfb28565a0742881813826108503e25e9f0160e07d82738e4404,
0x45a4def0e55cd0a3490fd0480609157955dc02180960601c1e00a7db2eaf0f20b0145d1571010381f609c071c53ee4206,
0x2851aac11255a984d2495654401559425faae6288fec68fe12566011652af22b2d0121100350c1831c6723d355bcc25189388b0abdac1970044621c251500001c0c0c80e0f0050d95e3c0bc1e416028ba2ae2020703ec1380e38a7dc5,
0x132e500b4f74cb124839d3f8b6211a404e6f0ef1940fd2f86,
0xa5fe18eb70b02b8552551643115274733530abf9247f52c5b109fa37c7c0a02163d86394f4413822104038fb1bc08ce74ef1c33281f8d,
0x555d400622e0f60d9359188522730b5da4f4582ce82576e0caaa9942d1528270442b024082298848a000e3ec1f1ce9d44060950,
0x50dd087c36089cb8c29783cbe2e9992dd1942d0a7f2a14a8b2a3df47a254369221b02c0517401063518ec64119159c62272160862f0ca0e8a07103e190e61d81c1e15710291fd7f08c4381815b62522ccb2968090060c0ce9aa8cdc1271008381f609ceb1090804f46,
0x1da9daab13593c0f60442081000e3ec1f1ce9b4022240a,
0x2aaeab0a431780c0c81d140e207c730ec0e0f0ab88141c0fb04e7d8eb10973aa40da091028100b,
0x5824375227190e61b0cac29921d81c1e00a5e0f20b0145d004dd1942d03a281c40f8381f606cfb1d608900d4a846918e7501c943684e0e,
0x5002e15890d938562cbe1c95878aa188b10b54a8aa573c258206560ca43a95816f8f8140ee108d00efc261012ad13a26a4b2aca11f9d8b1447f5488d1fcb32ca18d4a7f1596818eca85090881904a8b0186452a3e860c19c7d18e339887a11e9ab70b7a7295184a31271160020f0162310e36922128a80000e218bc060643986c32b0a5e0f20b0145d004f8ba6648760707802baadd1942d03a281c455c43e0e157d0fcc923f8b6210081f609c071c538c4246,
0x53d1ce82571887c2298290fb39d368a446,
0xb203925ee7b1d49ac888523b4ac1e7465555d56e8ca1681f6aa504e088560481045310914001c7d83e39d368094f,
0x5109700fc4e05a2f9b255347205ad587059e2a8622c4a8aa57160564558f0000e218bc060643986c32b0a5e0f20b0145d004f8ba6648760707802aaaeab74650b40e8a07115710f8381f609c071f60741f08439d08c6d0a,
0xe5195629495bd43228ac708c8f1b0801a3428fa15a292f459e3d42645d90227aa30cc90185d0509c150ac1304844084030a0181f06737ca53709e2e51a2c09feab97e57c5571885aab260102c0f09454000070e851030320383c014360580a2e8ab88081c2afa491fd4b16c42010ac68fb04e038e29c673a1187,
0x1220fc0146c51d147c525cf25214150ade8b1a5887c7a8e44b6f20b40cb9c01727f2be32bdc6e32803e9182310e1d0a2060fea58b63b128208280d01e0c346a100540f066629060b82a0980c058381f60e8dd10808e6d46,
0x2aaea007b0c45c6681b63080af10da141f102a504e08856048280038fb07c73a6d1483e78fa040f,
0x14425c03f138168be6c954d1c816b561c1675665ecbc0f893fce06d19591563d5975654da488321b8862f018190e61b0cac29783c82c05174013e2e99921d81c1e00aaabaadd1942d03a281c455c43e0e157d248fe2d88402158d1f609c071c538ce746,
0x728c532a14f69244f6861318e1191e3610034684a2a0181f60e8840420888e1210d00ac0f4a,
0x34950d9531d9423d8a0b1629e9d89410498c6d2420ac9005,
0x18127887868cb05e3cdd02fca3022b7a440ffd24aae66a60cb132e50ed4b6d2e91f113df5bd0d410255674880183033ad04b454ac02347f13c4f04023e9182310e128a8060ec4a0820a034078660b82a0980c05b665993a1a8401503c0e16c3f05a6c816b059c51f14973c94bea140e801f609c1d0640f8420239b4022094a,
0x3961e6f0f7e502115b3c7cc340bc81461d27a4955fa1a821da812ccd4c2346589b065c88c96dda0968a5d3803f87d2304621c0c1d894104140680f0cc17054130180b6ccb3274350802a0781c0983e0fb04e0e83207c08e6d00884007e070b,
0x6acda8f04ed4724b8be489cdc111380d9559513cd243f412018245a2ca4a2ecc568c4ca0002180962310e060643986c5e0f20b0145d004f8ba6648760707802baadd1942d03a281c455c43e0e16c3f07d82701c7d81d0640f811cda01120c8f06e2d29280fd0,
0x6acda8f04ed4724b8be489cdc111380d9559513cd243f412018245a2ca9facca000218096060643986c5e0f20b0145d004f8ba6648760707802baadd1942d03a281c455c43e0e07d82701c7d83e0d20224191e2d2928074c,
0x29afd589ac9e07b26b63925d3617c9139b8222701b2ab2a279a487e82403111eb468ad3a27aad2c0cfb0206ad0e782d4a4d97d40b58a060b3d00010c04b09454030321cc36194bc1e416028ba009f174cc90ec0e0f005755ba3285a07450388ab887d312a0410501a03c1c0fb04e038fb03a0c81f084047368044b,
0x2441f8028d8a3a28f8a4b9e4a4282a15bd1634b10f8f51c899fe4168600b93f9401f48c118870e851030186df83ec1d1ba210e702118a75c1104042a984070d,
0x39e289f291a4282a1fa1b17c209202a5f380cf60487c4ad1033ed652783662b56da19731057c657ab523305c94154150d4411d89504c20051162b2e060a81a4308deac8a22b36ac69fc5b073a4212404500010780b03c3012c0001c190dc0c0c8730d816028ba009f174cc90ec0e0f0ab88141c2afa3ec1380e38a7185,
0x14d7eac4d6535b388f03da204ba6c31872489d27d370222f83611138513d5594dec5ac390a3490fd819f64f28c52a6a338300480609157956b557da0002180960c86e060643986c32be2e99921d81c1e00a781783c82c05174013aadd1942d03a281c455c43e0e07d82701c7144,
0x1569d1ff98928540820a034982067da364f14a338300481e128a8060e61d81c1e1571028386c816b059d5750f0d046a81056bc7d82701c1f0089064784708,
0x863aa41fe88fcb94083ab2277021ea329a12404c207a1a81342744ce916b614240693dfac8ffae51a599650acb40484400cad8990900eac441de8666f1c822d9ca354aba9f99e0b529365f502d628182cf400041e02c0f1188709454000070e85110c5e03032074503881f1cc36614bc1e416028ba009f174cc90ec0e0f0ab88141c07860823866184ad78fb04e0388403c0f80447,
0x5be6e0f860850522c420984e04040fb4e00f52f80ed4ed410d041c111043e48268280581e0000e060643986ceab740411c330c256bf2eaf0f20b0145d004095f0a648760707802b3aaa9942d03a281c455c43e03953c115824018303394a4f0020e07d82701c0f03e0258ea36c8,
0x52f95a938430be640464ed410d041c111043ccaeab74ceaaa650b404e088560481040383f03c0f80963a9f6192380e,
0x8d42025a22a021690282261e03c4621c251500c1cc3b0383c2ae2050704d4903ec13b68484158220421c23709,
0xd259550d9431d8a23d6f3088a28a40f070251500c0fb04e9082b0440843447,
0x53594474f64d6c722f938522d5915194264c6cb839ea282e453d9bd3825abd44304656ec10556e55b72489844f7d63b15b515824220060c0ce529728d1fcce8257cb93c4f04c2d818f897b1015ef9b4e4a20af820b56cc020584a2a00003874288321b8862f018190e61b0cac2abc5e0f20b0145d004f8ba6648760707802aaaeab74650b40e8a07115710f8380f0c10470cc3095af1f609c071080781f06,
0x582522d46509931b2e0e7a8a0b914f64160e0000387428818190e61d83c30411c330c21f6550e203c37a050224400811d6151f62650d0e,
0x85be16d85ca99cac46f0bc67cfcc680915a683fe47ec9e6e68ce586a2c3d5c409194f12d1f48c1188703076250413f9806ccb3274350802a0781c0fb0fc3680e177081086138171846d0238806c60b8f,
0x14aae66a613573793390b6c2df4fac2e55885e1a15c1c68e4b406a100541995c0b8800a95609933b522d643d44f5760b58e0af456fcae32b77e02b451372b2d325095f2e0f0162310e0000e0630a64abc3c810a38ec4a0827f172d512f139876470cc308441901c1e00a1b02c05174010381f606ce203c37a8086d01c2905dc65040854094e,
0x39b54c97c97cc80e5c1297e7b5e91227b30d24f6883ba5e12b86cd3315f4709788a06b57a9f52192908d9e2484c35489ea094002c3a144431780c0c8730d865755ba3285a074503881f07860823866184ad79085b1fc22044631c4adebc0bc1e416028ba008b90496122846a11efc5d33243b0383c2ae205070941043ec1380e2100f0680da0389049,
0x1082f92059fbe05ad4f7c39b20191ff221203f595c514e68000838128a80615af3b1282087d82701c4201e0d01b49088,
0x8b5872ab2851a43ec07108028b145,
0x21328ca98db042b2c8122b80306818050672b8ea52e51a04af972789e09707034f47c4901142ecab17236d568645d94a2403a912c37a7c8978f1cb67280102c0f000070e85106437030321cc36614c90ec0e0f0055781e18208e198612b5e4216c7f0881118c712b7af02f0790580a2e8ab88081c0fb04e0388403c1a04107,
0x4be1caa63db36891da8693db441d58fd614bf218bc060643986c32b0a648760707802aaaeab74650b40e8a07103ea391c11022781783c82c0517455c4040e07d8273807f53b04473a05c8,
0x53db563dda6e33acb9605708055ab4a509615735be3e050522c420984e04043403ec2803d55c7039634b32ca159680900653dfbe66b9266020b8e016705af0e6c85a3f15cb03b4020581e0000e218bc060643986c32b0a648760707802abcaabaadd1942d03a281c40f810470cc3095af11022318e256f5e05e0f20b0145d1571010381f609c071080783406,
0x1b32ca8d16856ec24220ec4a0820a09a92011104341e0e07d8271a24484,
0x29e294fb19c87e8600900cae8ab9eae48881118c712b7a010c04b0300e0f0053c0bc1e416028ba2ae2020703ec1380e2100f05,
0x4f86f8506e042608265904e57120347fc56090060c0ce52a34095f2e4f13c1818f892017655adaad2eca53522587e44bc451b41051d147c626a85250db3c371b29492ea08505574e80008160000e0c86e060643986cc2abc3c82c05174013e2e99921d81c1e1571028380411c330c256bc7d82701c4204,
0x1609b8095f2e298840ea39d8ea0946,
0x1c63884ec4e2318a0f52fd47d1ac5821aaf581a9ef4405d201558c820127b571d25815d74bc548b5a86243036118dc3612e4693f30000e1d0a2190e61b0cac2abc3c82c05174013e2e99921d81c1e00aeab74650b40e8a07115710f810a391c330c257457247fd5af061dbe3e0501082613a92cab28c5234b32ca5a2de49c456090880183033a6aa3002a198e479841615d5128a8060160e07d82701c0f44,
0x6206d045b38845f3194bf43409c2247902e7dc6,
0x5904bdc727695874bed59936922218bc32aaaeab74650b405809c110ac090208a000e0fc051cea907cf1f40b9b43ec1f12,
0x86c86ea02e9e8a8222e3c70cc334ae698c712bbaaedeb04b0d295a17c2ab17ce403d9782b88fd9fe7e12c00d5e8d852f0797c5d3325d56e8ca1681f987874714fe5429516547be8f44a86d244360580a2e8020c6a31d8c82322b38c44e44317865074503881f1cc3b23fe0c3ec4a46e0aeca9160823866184ad784c27525956518a46966594b45bc9388ac1211003060674d5460054331c8f3082c2baa251500b0c80e0f0ab88141c000070303ec1380e0280905,
0x16412f74d6dda4f45b8ce8257cb95df522c00038643986c32b0a648760707802abc3c82c05174012aa650b40e8a07115710f810470cc3095af6f8f8140420984ea4b2aca3148d2ccb2968b7927115824220060c0ce9aa8c00a866391e6105857544a2a0180583857647d82701c0504,
0x29af88b71024fb032b6b5626b27108bf361e07b18c9ae9b89ad8e41106c5f08831270af0abb276525956518a469665942b2d0121100350c1831c6723d355bcc25189388b0aea80425150190dc0c0c8730d8657c5d33243b0383c014f02f0790580a2e802755ba3285a07450388ab887c1c0fb04e0383,
0xa23b9d04ae310f84aa6b81b727875554c5f0e5d56e8ca168a9413822158120a60910281009d4757be7d8d,
0x760ef130f289f4611b72e57952f74bc590a910011c4ea1c8b8110a43c036089bc300ac578faadd1e0f89945e2bcc2ba6328b43c86c648e60e82c1d86428014071c45d07855c43e028040e0da488862f0181f609c2,
0x251388dbde08e2751f77d68003]
private def records16 : List Nat := [
0x1ef8ac49f4222915e9e4a20082c16705ae826c85a3f110970360b58a3d0c86e0607d9f702925011216090421023ef502048c,
0x2507f1022d9c422f9f77c67e83,
0x6386614494680c3360464316abb0fed57a4a4088c657b59ac61bc893343c0f61c99057ad52869e6bc11073fccda488862f0a0d281445327fc451d1bc212d44af127c4a5b69763e24583a05c1496e5397e3144c4d311cc4130ee0630c5ba0c86e0607d9f7028090110820900808,
0x8ac7d88480302487ef403648041c0c04b0303ed69154034b105,
0xdd87f6a00af49705206c11180562b92af8b8850074652bde2e0b0b729cbf18a36d189abb04de6239f1285984d21f070190dc0c141a50288a64ff88a2fb04c612984b26209877031862dd0fb3ee050120221041207,
0x20d2ade5d100452b8701382ac795ad7d8988aec118db4116dd81138700001c190dc0c298a1260dd0fb3ee051de02210406822108910b0c07a374081f9054802741013,
0x37b6e47d888ce8219bb2d43ec8901a0883511ba301921049,
0x157d421d3fb446d57a44713a8a4d2022e58a0d281445327fc4512b07d9f7028ef01108203411084206910b0c07a370808110,
0x51c5704cc50a4c2022dc9a31ae0bd0d4106392f448942e22bd31b0abd4fc8262010c130f37031a6119d8f2b2c2e0f725621e9eaf6382048a0fb122a787f9d02e85c57e55f749092263ea8ba5243645a5565465724d2f5a9c521a05ca347b84817f1363bb94218f1505e936220823b09e1e0060a01c0c09a1d8ae420e657ce1010054c008160780a0e0602588c4384a2a0000387428818096542581300fec3eb0fc5ba1f67dc0a0240442086,
0x155bd4634a604215f10489a0d01c01828278242097a159284c442315d822db68227bb0020780a128a80c86e8d9f6520803fc4aa6997442bcfed57a4a0d281445327fc451087446d11c4a4088ac4335a0a7aa87304e09842140a60597c2c0140b06c010380000e0607d9f70280904180f2101008,
0x21413441210941f9b90080f50d5d125b647ea15a65cc3d5f195f0202cf3c02d7410fcd906c2d1707e200b62bfa1e03c7d2304621c3a14447091a246bb7505054b9600600f8491fc5b10804020ab2146111587f8954866900d309cbe2e8857b414f550e61600001c0c04c210a05302c0a058360081c0fb3ee0501208301e4207,
0x11bec7012b87070c012018245a390065fa8263cf031c2eea940e06b88a740ba160020e06025800038181f6b58110837604246,
0xf0cbd1de7bf13c134ca00e04ded769caf8f40364ab92affac02d03dd4f550e6160ba028160d8afd814020703012c0c04c612984b237abec375b743ecfb8140480885,
0x65214173c4d34525b2051f4e6c51b293e457a7523fb6802834a05114c9ff1147e85229eaa1cc2c17a2781c1900a05020010380c86e0607d9f702808c071080fd2048,
0x2041080816cab1fc851c309cdc556402ce9a682d7413642d1f8b65d8b029fe240154d3215e27000070f0be341f45b4bb2622a453d543985802810008bd13c0e0c805070190dc0c0fb3ee0501180e2107487,
0x329679f50a4bbb0a3a3ec8423705e1045,
0x1400d34d145ec8503c95d256cff15816ec58241a6111e63857f51857b9800c09960715d456f048ef301b861b7cfb1d3a9ce806c9572402058602584a2a01ab15a636157dba1e1eefa2da5d93115229eaa1cc2c014080045e89e07064580c0a0e0321b8181f67dc0a02401c4206,
0x2ae0fa1a8214a586e34593a4899aa402081c44b7a54a1e98c4b4a7361112ca527c8af4ea47f6dd8db141a50288a64ff88a2247ae5f45b4bb2622a40643704c0602c72115ff91e6f9643d024f04621cbd13cfe154d33414f550e600007030be1600a040020f00e0c8055dca8104140680f0703ecfb8140460b80f84787a7282106c0fc100d,
0xa557e86a1e915de433f48856817ea0ff61181083b4a05335300421822f25ae080f8ab21469cda34061db1d12546c13023218b52c1bf30f8e7f8ecc3e6900552cd5b21563e9b4c186a74457905130d5f905020079e79b868643d47e69f7a940a4f79611fa5c29a8e3ff95d0f4f55c102618025024511910360c980d3c3fd2d10167eda8422c2c16010780b03c7d2304621c2515082f900a0001c3a1440d89a4212cc6ce911c246891aedd0f0be3f83d5ae4d07d0a453d54398582f44f038320140a040b018081c064370303ecfb8140480385,
0x6763e857ed894edc16e011cf091c85ef640a3d17776011b55e911c4a43c0226f0ac583de6fa1379520a45fda9e5c2a8283fc7317a0e8b0278b40501c808201916030f80a01038369220c86e0607d9f70280904,
0x2a1d820e1308008789d134909019341a051eb0780b03c251500c3751a2782440ac1200c1819ca5278010703ec1282e0909005,
0x150ec4009a264245a60f0160000e6e9a05f0b019034041c10f9209a0a08242ac462622e519613398760709e4db38c72f63ec5d00287e0d8b8400c043645a5564d24316abb0fed57a4a4088ac57269c7b86025888508574fa0a0d281445327fc451b69764c4456090060c0ce5293c5213c1008140b0f2af32e010321b8180783858447d9f7028eb84,
0x2350809d2876b304db31f8bf30102f0203e2ac402c2a083821f241341410485588c921244c45ca32c26730ec0e13c9b6718e5d57b1c07d8914e81743f06c5c218802d5761fda851abd27514886c8442d180562ab36d2b92692ed4e7d0a10a6222b2e8121100a00c160607919d5e294a4340f765c9e2782b088041e02c0f014020703012c0001c190dc0c374506940a22993fe2288fb3ee0503,
0xa5b7130d4202876083821f2413414263a3e1b065cb548d195e9bda69a22d8b5641c422fe1c98498c5621411539f42842be0ac582e8121100a00c160607919c82578a5600a43dcb09e5c9e2782e916d292f8041e03c020707d2303012c190dc5afb74222c2e2117025c2cf5143fc3a1440c0183ecfb9de05c1205,
0xac0a165ca6579081e410058ef8fb88278a8605,
0x5309b20224d37e805161b4b8dc30036c7148bd93633ec63cce17a4d89e1e006070301d8ae399619761583808a740ba0080a010380000e0c86e061300965ba18844585c0c298501087d9f73bc0b84,
0x53c8194a440cce420640c09a070060a09e090825e8564a0020780a0e0321b8181295ba1f680c411388ec1146,
0xe2d591deaeb0749b19cc65046e7c49fe6925c0da365d5e1e4100580a269ab0fc38ce3103288c070d3d912202acd5e0da3319a4411c63022da5d642bda7108be6e2612631587b06c110e43f0b8742c3a530a02107c010081c1b4910643710c5e03012cb74310885f270b0b8fb3ee7783,
0x7a4f4a304aad0299a98178cb143b7e632e7663fbd0d416651155972dba22bbebe4b6d3a360842493d922bc6a11808bd3f21007c131337e38f37151aa5b39476137b3f32c5605a878e04bb0e8108a370c09e0ba0d85cdcadcc71ea4110ae58487c83d6a7348c01728d1ee1205fc4d8eee50863cce35a5417a4dbec22082278780182807030268762b908398020f01e028fa460602588c4384a2a0000387428818096462585c4e828669a1060b82a09962105961b1b02c050040e1306e87d9f741e1244,
0x21118c2e08beb708b6a7440bf24fa62886c626a166623ac4662098770365d5e1e4360401602802070190dc0c186212cb7431088b0b8fb3ee83c3,
0x116937bc39aa4290457c5281981f68d93c528ce0c0120d01c01828278242097a159280081e0284a2a01b16e9742b01050f53090890cd138660b82a1116176829eaa1cc2c16250000e060265884160e07d9f70901144,
0x7944cdcfc178c5a4f5d60142cc6f5819f6008602586eb0965ba829745c943d6ca821901c27936ce31c0d8dc4b934db21309dc3623e856279d97e538fff6d220116c45f388c6188ac0890cd6804e1982e0a8265884160000e1116170c86e06148a7aa8730b058940a0e07d9f70900904,
0xa842036781835467208a52c269e2c532918be282a6229a6ac4e01064372e8a459008287a9849ffeda44022d88be7118c3115811219ad053d54398582c4a270cc17054132c420b0700001c0c088b0b8fb3ee1203,
0x537b169aac3904429421f5a9c5e888278060a01c0c09a1d8ae420e658ac1050f53092b0224335a08d1eea7aa8730b05d16251982e1382a099621111617008160780a0e0602584a2a000038181f67dc2,
0x2577a7b300640ab5c148578543a144e72e4b65e9c77287e2b3a28f8a4aa2017f154307118c117d0222b93162544c154d32f8581d80001cd001866c08c855a904106437098d526f62d61c85538f70c04b2842bd0f0827ad1a26c71e26c4f0383b01412cb74730504d2100f11003060570041c094540303ec2480e41c7485,
0x59a483eac89120d3c0f61c8047fda1a5c0603282b20eb162d0ef180a10531425815d70955d8a6a1c5626c670e037188228369c8bac701a0f343cf0f800038862f1301285cece1d6fa2f26d0be12f9dec4c457a5213638f1362781c1d80a0965ba008380c86e0607d95301cb049f8970808381e07c022e74230823a872d0,
0x13ec6f6742dc068060c0ae008785e89e070763980a0e07d84939471c4,
0x27d8dece86383f00c1815c010f0bd6709b13c0e0ec730141c0fb0925043,
0x2042c6685aac62c12890c37d4d458531f1101f6e950a0da1c45508406202a6334c133d8112f8b17a623f41600b000070643739c76340a40d5e2217c9c2d87e0213625c6e06cb1a8c4ae4adc4c08db95ec7d8ba1772a041098d526f62d61c85538f70c04b2842bd0f0827ad1a26c71e26c4f0383b01412cb74730504d2100f11003060570041c094540303ec2480e05c8385,
0x10e8a0329702a2ff62a1404729fc7229e4f629ad47f76932fa683e29bdce5e9d64d8e3c4d89e070760282596e80247e40c0000e060386e1be3e0501087d95301c25c9a03c03f0254783a0442083e1de04a0450,
0xc487b434390c06023d65fb62cb81dea5004450825c0fa8f4ec2887,
0x129aca79768a7fce8a85aa8a8b650ca2d03a58ed9a6623858e5b86f8f85805047e5421080c53026f29365d6b48e5847b119c4610f8160000e060a6f4c04831165ce5e9d64d8e3c4d89e070760282596e8020e26c4b8dc1f654c0709727007de3c0951e0e9068221041f0e,
0x4a6b29e5da29ff3a2a16aa2a2d94328b429bdba7387dc0904420812b9d3682b08,
0x14f4532fa685c78e19866963b0e963f6e164581426f94c3e210141d81080c09931b210b63f963d1b0200b3ec051637260462e0e1c2a3f725627a671f4bd8e08a1887a0fb1229fe9ca54740ba0f816010da4880003874288862f13073aee54082759722f9385b04c6a937b413d68d028269080784a2a2f4e3b943f05ac390a9b12e3703658d46257269c7b93638f1360965ba180960608850857a278060c0ae00878070763980a0e07d84901c0b84,
0x30e1deace62cc45643288c06a9422284144a085,
0x5471e306af5b0fc9b12e37124178681f0f6ab0f01c8e82f938a58b621008068106a937b16b0e42904f5a340a09a4201e128a8099365388c6088440d96351895c9a71ee4d8e3c4d82596e860258182214215e89e018302b8021e01c1d8e602b48e585c5904483738160e07d84901c0444,
0xac7e547ac0fa2b8a0fbd0100746a395360a7695c5e0988c3499fdf91966862fc48551aa78c1ffecd255a2710da331d9273a65c941f1047115195eb2294c280840604c9b29c44218da41ec9220404045cb0e42f0342e1d0342c82971b81b0203e3549bd97c2d08831271872b921f02c021f48c1b491000070643710c5e1a42241b9c762842eb291802154e3dcbd0c04b0f0827ad1a26c71e26c4f0383b01412cb74730504d2100f11003060570041c09454030b1a8fb0920383,
0x563f591605094c29a10141d81080c4c1ba808b41f66d1e3c091587786,
0x40852b563380268e0906bd12250b931b0a82659243a283d45c10cfd8462e0ca8f011f725627a7d2f6382287a0fb1229fe951d02e8e80f816369220000e1d0a2738ecbb95020972189002e09824a2ecf144f0d8c0591d63534a9c7b86025a8050857a1e146f5a344d8e3c4d89e070760282596e8e60a09a4201e220060c0ae00838128a80607d8493682644,
0x77211af6430fb1f51d0e09461800b0dbd14ad0413d90216339a320418660ba0a0a80003874289ce3b2ee540825c862402a42e0505260928b946f5a340a09a4201e128a8af8503faa52cf144f0d8c058d4d2a71ee4d8e3c4d82596e860258182214215e89e018302b8021e01c1d8e602838a0190a98be1c964b3c1bc591c7d8493687484,
0x7364f445dd177f6e4f55003ec4f0da09273a9f46,
0x9516547950afa14fef414f32a14d7233b4a4ce6c6d24453792bbe620152454281fd529678a279a54e3dc3012c4428420306057500530a02104cb2682c650741f1de38b5643018c3202cf68a95ace02c9f5317c5c39c3106c602c6ac80e478378b23bacbd10c5e030029809a022ac9601ea6c71e26c4f04b2dd0043c0383b1cc050703ec249b473a05c5,
0x951efa1516f4150b2a14ff2314f297b94d66d24453792bbe60c5150a07f54a59e289e1b180b1a9a54e3dc3012c4428420306057500c80e478378b2394c28084132c9a0b1941d07c778e2d590c0630c80b3da3acbd10c5e030029809a022ac9601ea6c71e26c4f04b2dd0043c0383b1cc050703ec249b4504f785,
0x1951e8919f4ef0a8fd80a8b28f4a85798a7f3fcca79d1b3a769653289d651aa9943bc4619328b4c580590eab2ed060354ad670164f0f8da488862f0a6f739d62577cc2e0628a8503faa52cf144f0d8c058d4d2a71ee180960608850857a018302ba80640053013404500f53638f1362782596e8021e01c1d8e602aa62f872592cf06f164729850108265934160e07d849368e744,
0xa73a82197405264cc0738f345,
0x2a4a9d50e151a52338fa044c43d1f44e52a029d413ae1021e6d3421e53b0ac1c0452caea6284b22caa530a021018132c9a0b0086d2440001c190dc431789808d6e71d8d0290561e0de0c480170663c5ca37ad1a0504d2100f09454195e281fd529678a2786c602c8eb1a9a54e3dc9b1c789b04b2dd0c04b030442842bd13c03060570043c0383b1cc05071400fb0926d03,
0x2681dc203483527c76804c720558d05de00cc441b4d4728c2401995321526117cc82c404044390bc9cec8c0d0b8740d01e02c4621c0001c763f8d01584aef9878378805485c0a0a49248663c5ca37ad1a0504d2100f09454195f150a07f54a59e289e1b180b23ac6a69538f726c71e26c12cb743012c0c110a10af44f00c1815c010f00e0ec730141c500b2c8fb0920bc3,
0xb70df2c07c28428298210d8130581502817161e50ccbe02c0207098374b2cab0701145d2cb60001c0c0fb0922043,
0x25204475284ea4a84108298a12c0dc37c531f0283b02101898094a2358942e72909b1c789b04b2dd15878378312005c06c602c8eb1aacb37b1f62e82f44f0f00e0ec7301403060570041c2b0701145d000074ecbf29cb706437151afa3d12a1b491438ce311392cb6431780c0fb0927783,
0x1b7268021064cd42e8282a09965f5976f63ec5d0596d65924a2ecf100513cb80d8c0591d635518d2f5a9c5ca347b936350863c5e936220ec278780182807030268762b90839a80008160780a0e0602584a2a0180965ba1f61242,
0x29dd8746169408598d8b8040167ec0a008ff40e41117c1b0889c289f040d6e7f480c18020e67021ea54909e1344688504709047e6aa0205dcf90d5b957496d88c28d8f8260a3e89e8a4a901e78acbd001f0041e03c020707d2303012c190dc53791ae31284b2dd39cef3dd1a291801972657ca4282b65411b08d1b897215b5f7194b744493d5900e851151efa3d12a1b4910c8ace3113910c5e11fb0f4093c1188715878378a779fc5b108045b934266a3309cb938cc520c1741415000070303ece91b50881000f82e0344209,
0x7e842ec145254201887010d86fb3ebc6f57d93c528ce1c1c300480650856633c1bc2a94ef69802028040e000038321b86eb6e846b739de681483f8dc4b90adafb8ca58b6213a224808b72684cd5eac820a13874288665c9c6629060b82a1c2e506b9d0180962a35f47a254369228719c62272218bc0607d9d236a1102001f05c0688,
0xa23a5358c439d04ae53c8c5e616c0c53f8c6a61d950a31dd546209516320b2985188e6516836324626874160ec321400a038e22e83c2cca322951e628b38fa2fcc43d0a74e52a2dc1f014020706d244190dc431780c18625378c4add39cef0fb3a46d42204003e0b87,
0x520344f55973d1c58599c87142b6bee2b8ca58b6e888424808b70020e2688d1eac8074288184cd466139727198a4182e8282a1f6748da84408007c6]
private def records17 : List Nat := [
0x2438a15a7a3d7dc5227bc624074b2b2e5b74442124040342c3fd144f45c196ae5a896965a2967e59aacd299a8041c468f56410509c3a1440c0ccb938cc520c170543ece91b50881005,
0x29449bdab1aa62f199b19205ac571d8239471a8b6c19868cd6c611fb36801035714420800b3ab2e2a02d7412406d90a22a30b4b04834340b0ff4513d17065ab96a25a59a0e5a29a0259f99ee59a8041e0707d2304621c3a1440c09d050ccfe468b9600e33148305c151f8b62cd63ece91b50880785,
0xb4c400f1d6038da21fa5f0bec7c3a3f69e7c8a56b06751c180246600c61110047ad104544221408082ceacbe1c07d82d74124066001ead90a22a306c0768b4b048fc290b82c004050081c0c04b0945400007030ef09c33468d0290072b8cc51f8b6170802cd76e2cdb3420c170543ece91b50880bc5,
0xa5122f1bc8119f3f3760680ecd6c1a0eb356c7eca744578d5f908079b8a8901a27a010781c09c3305c153f91a6003ece901c08807dbace12100f1a903e9980e8d,
0x43a4eeca030b57042cc6cfd8200b004705072fa0be3c0224e1bc2b2b448df0e42a55642880a71a60f804180960000e0c86e29bc6250965ce7b9a0520a8f7d1e8950da488645671889c8862f18094b3c149451d1a57ae03369425845110bc4107043e482682820950bbb721189859c410e2816705ae826c85a3f16ccb10c5a966b59b41e220060c0ce5293c23448e13f34401a8fd9341cd0133e4de4a2756333758a391c330c2c01c6629061982e0a8d193516b88ca5a3e9181383c23f61e8127859bc8c438187788d76e8020e07d9d236a110841c42fc0688,
0x261d9882616988e9dd8d8626874160c8500280e388ba0f0b39820e46891c27e6880351fb26839a0267c9bc94487c1e01402186253791ae312b74e73bc33600628afca72dc190dc547be8f44a86d244322b38c44e44317847e821f2413414104a85ddb908c4c2ce3ab199bac51c8e19861021c502ce0b5d04d90b47e2d868c9a8b5c4652d1f48c09d9643d024f0b3791887030e33148305c15218b52cd6b3683c1c0fb3a46d4221083885f87,
0x9876620985a623a77636189a1d058321400a038e22e83c07c050081c18625378c4add39cef18a2bf29cb706437151efa3d12a1b4910c8ace3113910c5e0303ec1702518406c5,
0x10e93bb280c2d5c10b31b3f60802c011c141cbe82f8f0089386f0ac404eb4c390a95590a2029c699677220060c0ce5281074f08d12384fcd1006a4e966d9be6179675043e482682820950bbb7211924261671a53562584ccdd611ca38cc040c20f8020f01e01038180960000e0c86e29bc8d718942596e9ce778667b9a0521c6629060b82a4316a149451d59b4a8f7d1e8950da488645671889c8862f08fdcb21e812782310e3464d45ae23296966f3e9180604ea0b8aeb816705adb2168fc5b166b1f6748da8442107106,
0x2856f4442124042cf35f02ce0b5d04d90b4f56410509c3a1440c0ccb938cc51f8b62cd76e2cdb3420c170543ece91b50884205,
0x1171d35f662ac48359a3c0f658ec722f93811e44738810a9011d0bb3eddb44d87f6eb170200aa281a60ebe81e0b40501c4ba6c80820191015370c01c04361becfaf1bd5ec7d91fb4f14a3387070c012018245a390065d67b87070b67250621ae9c9d05b966fb7166d2e10059ac3e0080a01038180960000e0c86e218bc0606eb6e846b739de138669a1d6681487198a4182e0a87d9d236a1104,
0x499f5024997571a6261c000381813866681c6629060b82a0d02820928078640709e5e80a5813c528ce0c0060905659f4020e07d9d236aeb84,
0x2a2786d9e18117216a495003ecda90846eb0ca03a50f86f09,
0x3870b45626f611354854820042d03d6100552cfe3f0342e3088f31c2bf8af62baa1469208a30ade87ecc09408ad2fb46c9e29467060090680e00c1413c12104bd0ac942cfa0103c050703012c251500c0abe0d8b74ef0fb3a46d43,
0x203048180ac672406a54689e27831b4c001070251500c3bc3ec210460b09005,
0x13d93cf1c911d2f935d4e15c33dfd65704060003ec0cf2c340f54ead3d903b49d75824523a04a56e9ce77bee0f0d4626092490cc744f4cafaf80e5c820a13874288181982e0a972092c24508d53c108f422fefb92082c503faa80141652cf0641b02c05174010ca095f0a648760707802b3aaa9942d03a281c43ec456090060c0ce5293c0086c9e810ac385a4dedaa410100f8381f6749d7908388039208256ca0bca,
0x15094c5921058fdd82a3d587d0e07a08a950ba5a1ce4b406a100d00cc440710046c0e82c190a00501c711741e0fb115824018303394a7f13c4f043e0083c028040e08c438da48800038184c04e0fec3edfb83f16e86c9e810ac385a4dedaa410101f6749d78463ba420e200e482094a,
0x14e0be595c724dccf62c342dbe0a244f6417586b204cdfb45c9d61d0a2218bc061ce13a0a1982e0abee0f0c7d9d23893241e4c08549d8200441443284c3cd2f00710,
0x511d3c5cfb7868fff89120d6d0f6253c72b20beec8624e1ce05020010383a07d80e078e7a3b2760461101788a264054c,
0x33a304a4ba072b46843e013d9d382d1616f85cab10bc4eb9d034309377a88f2e08631c50478230afe1d2f49b275a9d48af65a0284f023e2bac041003808c8ade8eba1fa0898ad2fb02071b2d12cd3311057d1c4546578a06857d4282e1d290b59e26f6663a484c35489ea08b42d001f014020703012c25150190dc0c0abe084b74e73bc277dc08238661843ece93af08c774841c401c1609,
0x1481c529c9886706451904ca18ec3a1919a2801c661c41e238a70be1140d0a2f9fea14170e18d5ec9485a18bd1fbcf137bf096006af466a968941146480d488d1eeb32ca1596809088018125a3e800f802028040e060258862f0181895ba7784e0407d9d275e118ee9083880388,
0x782803d42c350c4f65013119039ec96091f852739562005058abaeaf8503faa52cf2801f66d1d790838c0f83f3a35770fd1ba3d1920bce,
0x54c8406c0802c053e808933b4c85422b4d643d5e00e0bd0d4017548953375abd4010380c86e061306e9ce13a0a1982e0abee470cc3087d9d2388eacfe844881220dec6078a330c,
0x1532101b0200b014fa022112b450a94590963010380c86e061306e87dbab0fc7f42248878ae708,
0x297fccd4c05b666785bfab05ca944ac44b09bc2f52867ca9d75a1a03b3088683acc111fb29d219a35028200587e68d8470a98468a844d3878020700001c190dc0c11ae98374e73bc270cc17055f70fb3a4eac3f1fd088ec2444d62eee0e70b9d786ef0f,
0xa5ff335307d8da39d2dd2fc5,
0x2948909697a9f6368e746116e6920c87,
0x4851325c8572174c9f3274ad54af52c53d4cc915a74861217c8d32384fcd1006a532cccfc882ed0b6c2e70b7c3c0e00003818235dba739defb8100ed51c330c21f6748e238373a3080d01402e5e8a,
0x2428992e42b90ba64f993a56aa57a9629ea6648ad3a18e90c242ffe8469b944709dc7e69a0200d49d2cdb37cc2f2c4172ad3e4b0d295a08811219a0a058362166616abaf853243b0384f26d9c6381b1708001aeb3b819e083ac0b4cc201e014020700001c190dc46b84b2dd0942e73bc3305c1507dbf711fb0f4093c118871a326a2d71194b47d2300c09cb4ba38661843ece91c47567f49c8447612226b17705cf140f8cd1b80891,
0x4b84003652571c113380893643349e0501c080645a8410f9209a0a082542eedc846431695b7b14ca32aa49d8870a8da1958671f4638e0621e84788a7fa72951842e969349092261aa44f50451b20480f00521a05ca34b32ca15968090880081e028040e0da4884a2a00003874288862f01811adce13a0a1982e0abee0f0d5604080470cc3087d9d275e118841c43fa4e5d1891576448c,
0xa703b0029de0585148d8ed24c6e00bcaa46e6cb27d4c5c17cc856880986c392073d90fc743088f31c2bf8af7d74542ba8a062b7fd42b4ca5e146d9e278d52948219cb428600900cb518d3e780d2ede79860158b48a38ab198081854007c010081c0945410c5e0302afb74e73bc277dc400fb3a4ebc231dd2107107,
0x634b31203b28565a024018125a14020e07d84208c9004,
0x634b3314b2b2815968ca8242207da444964484,
0x31b2782b4a942b799c2ba8600900cb548af7490aff430041c0abedd3bc3ec2104648896c5,
0x1479846381a5aaedeb704a2a01813a684182e0a87d9d208c71c4,
0x564563d42aa94cc2932b6506c64a10328b40b0761903a0501c280b02797073136fd848fce0047122f1cb79d85aad58638e04788a610ba1f872088363c1bc3004670f80a01038128a80000e218bc061306e9ce13bee188442f9381f6748231fa02a7f46,
0x56058fd420e94c2806c7102cfb0140f8040e1306e87d9b473a8320482278683c8,
0x997296d9962356458008081fa782682c0198a84203a982008041e0707d2300c260e709c3305c1507f61f6fdc1f8b75152883ece91dd2fe1f1cf81f7862089,
0x20238e5fb1ecb82662507f80001c190dc0c340a427822b04803060672949e0041c0fb0846f0202c140625c0701f81c83841825118288f,
0x39c26d8e13c1b0386e0ed363254d6149e8ab1e3108c5e31a8c763209941d2d6a02e802a99787c05070312b74e73bc277dd2a0c8ace3113910c5e0303ece91bc080b049fa0312e03808b9d03e0b81120e1060951,
0x2814602f749f37a5b3644b325ae9d0d4201f9a470ba44688780b07046bb74e73bc270cc17055f70f9152885c2cf5143fc3a14447ec3d024f04621c0c0fb3a40fdcf81f05c0907,
0x12d03a8096b55adc140b06c5acc9b700549af4cbc9a75ae6540f8040e04e1f0fe2d8848a9441f6748ee9bc07e1016093f40625c0739f03e0b8e,
0x29bcde1fe6681d2d638c150e65136bc4279e913985a9069422523a7a2c13b54d6d5365586e1e07b20061b0e42c68fc7407c1c1b491030252b74e73bc3ecda2410f88e09fa0312e03808b9d4180bcd,
0x15aad8eb791e5aed845af75a5122ad2218e5a2c11ecac5abcbe110621abd38128a80604831982e0abee5a9c4e1184fe2d8841165ce1f6748231dd3780fdd1a38080054a,
0x29e294fb19c87e860090380313c122f42b004050703012c0c0fb5881143,
0x558760e08408a530ba5093c55915d7c28ca6483a1d92f12801c1b1c41e0200b3ec0513115213c10f802028040e000038321b8184c1ba1285ce7787d9d475e1181d0400281103f486418094c,
0x516f9c0a399b8f335c1842811e5103a639822d057f3f860215ed1d715d412018245a2cab31489d056f47ecfe515a41ab7da365b0e76d697ed214ee58c5d303c47d5d8479b6aeca5352ef04730f802028040e0602584a2a0321b818157dba11ac483739de1982e0a83edfb8804a8aa289fe425856c11f6749d78460741000b0145881f8a,
0x2a64203604016028ec219aac04470158454585d43123288ea0081c00007030270cc17054521d43ece93a508ce8c3e07f780e709,
0x1d9300a292dbc896632e52d74e8caf1a894d1016b93f36de23f4b855aae1e9e98e8122847a787f9840f0160e0fa4608c4384a2a07428818739de138660b82afb87c7488e123448d76e87d9d208c0fc3e02473a0b88,
0x102fe00030d0253622a400c4691858d1496c95b1d42581306e9cefb96a71392a1307d9d274a1181d03f0c81f11c0440fe090c,
0x11786840a548c1e8e91f4f48a8fc8963f36922061ce1f66d0bf8250442b04101197ee74a,
0x15096c75916cd32c4caf32e52db1a840340331101c4011b03a0b06428014071c45d0783ec4060c0ce52b004f13c15b2d6c55b07a01b24d255656bf146c51d147c525168fecf10d91f0b60e752a8b913d210920216a5a003e0083c028040e0fa460184c0660b82a0fec3edfb83f16e8aa5196a71396ad1f6749d78463ba4206,
0x14f14a8d8ce4a04300480609168e40197b796ab6391e610585b3c40d0084a2a01806c5ba7784e098160e07d9df75e1184,
0x1a1a926396a947ade6101971604a2a018e41680907d8422244244,
0x52abf4350f48aefe2a66a63a442b50edec0fc98c144546851d211023605250205e11b3c0407c133a2b622e44f7eeadad07f08c439eac817282874288664a146f58888d13c1128a80616d3018303394a4f00213adc9a1060b82adcaee540820a03407be6d99664e86a100540f0381f67482382503e0e86,
0xab83c17a1a811068e244be0198b57a98d2c461218260bc0408c921244c2dabf36e56e5bcb54d254331c8f3fcc2094540cd3420c17055f75dca86ccb3274725a0fe2782350802a0784621c0c250410501a03c2700c1819ca5278010703ece904704a0b85,
0x2b498d3e8e0d2fe6198d52d0e610980408c49131f728c822da603060672949e0041c09c0d0a43ece93af04b0fdb2a4105e0ec9,
0xa557e86a1e915dfc54cd4c748856a1dbd81f9318288a8d108811b0040bc230203e099d15b089eadb2b048a40d0d0b6bada6a37ac4400c183d47256c6764168294b9468fe2789e08044621c251503a1440c09d050cc17055f7250410501a03db32cc9d0d4200a81e0703ece93af08e0945,
0x14aafd202ff8aec2d843b6b64a0820a03407b665993a1a8401503ce92300626d02383a2fe3101e4278425d25bcbd080d9ce,
0x14aae7ed91fcb410ef2310e0604efb92898950208280d01ea29664e86a100540f038d43d0a62661f674823c2997ed986,
0x1e29449ec16ab616ddad96df99a983f2502178681604e1982e0abee1a8401503c030f50f4102546839d4a0820a034078383f8b62107d9d208e0e8bf9bc18c0bc8,
0x52abf480bf219f8ae93b08c298998da0c407909e10b5997e5d08,
0xa7673f6c8b9167e59afcc2f204b71ccdf74c4a86cd452cc9d0d4200a81e168a5a596a25ab97073d450ff0e8510302741494104140680f0703305c150fb3a411cbf8c407909e1082e6b32fcb,
0x132e52db32c4cf3138660b82a9f6748c517f0f92f86,
0xdb15b2dcab6fadc3e86a0812a34061a50410501a03c1ceadce7f16c420d4200a81e0707d2300c0fb3a411c1d17f3783187]
private def records18 : List Nat := [
0x14ece7ed91fcfc8f37cb21e8108ad9e372148463616e99996e73f8b6210fa4608c438181982e0abee4a2ee98950208280d01ea29664e86a100540f0381307c1f67482383a07e6f06,
0x54b99fb647f3f23cdf2c87a0422b678b701a2310e062684182e0abee4a262540820a03407a8a5993a1a8401503c0e07d9d208e71c4,
0x1860e28b0c6300220d8441894ad511e89d27467100d140408e708,
0x12144c97215c85d327cc9d2b552bd4b14f53324569d218485f3ec6d06116e73ad446,
0x36c56dd823487790ce6c204b7888c2f218944ad46f6ac912a6ae667c01912dde245891e7d7fcdb9398a159603c0280e040320e0238382403048b459566004050080001ce709c3305c157dc945dca8104140680f6ccb3274350802a0781c0df637a8dd6dd3bcff0e172835ce80c04b0308e19861010b768fb3a411d6903a7460b8de8c22dc074b,
0xa35d81b08108c2f218944ad5ab10ce912999eb78c01911f63a0108da0448c06f43f0c22dcd64681809a6e74f,
0x8a7ab54a27a032c020921663838dfa7d780405070190dc0c04b2ef40c37abec375b743ec1203a5ba92c1f3b003e5049,
0x4c473104c4d26d49bb26f42449893ef104,
0x114f513d5aa56d31f61081d24b07c4486,
0x56f75bbfa843350f375000038660b82a2e814080041e01c1907011c1c120196fb04292a198e47984128a8138021c2e506b9d0180960606fb1bd5f61badba7780a0e07d9d20480e9d182e388e708,
0x15bcf64a29664e86a100540f0381f674823ad2074e8c171bd184074a,
0x10b6cccd0b7f560b952895883f4d32de5f84,
0x1e93d28c07694090c11797015bd4deb60cf9ad8d01b43001eadfc5bfcc00d8faff9b722e0b35400b3f4894b318008c439cefbaee543665993a341cfd93464d45ae232968fa4606a100540f0b452d2cb512d5cb839ea287f87428928208280d01e1982e470cc3087c71e01c1907011c1c120196fb040085bb692a198e47984128a800870b941ae740602586fb1bd46eb6e9de028381f347d31ffc813206c80b417c8050604e8282a1f674823ad2074e8c171bd73a308a,
0x11190c361695468c6ec0e2e2839bf483a1e902cb8c1021797010e4fee470cc3087d9d2089181e29bd3886edd5c40910600683599a65bd0,
0x3c5760a09a344b09b14a08d5a218222d2a1118c71204b738bc944eac667e44b829bd6c19f35b1a02855a9d6866da180290d02e4fe4fcb81adfa0a0403808e0e0900cb7da38ab198081841d3810010084621c0001ce77dc944c4a8104140680f6ccb327437d8deafb0dd6b76bfc385ca0d73a03012d4950cc723cc2094541a0e7ec9a326a2d71194b47d230270d4200a81e0703305c152df2628afca72dc190dc0c1877031862dd3bc3ece93ad08e0901d3a305c6f49,
0x84456267716258b0c219a653a88ea257b914cd4c00007030e709c3305c157dc3ece93a37561f10716e0fd2fc9,
0x26f2513ab2dce9ab999eb849f48c030270cc170543ece918a746eac3e20e2dc1f89,
0xa826441ade3e027d6806345c1c81b5a09b0bf84621c0c39cef09df70d4200a81e250410501a03c1c0fb3a411c1f07c294838b71c52f8340a001173a070f,
0x2231b086234b5204a9f5a6e6b78cfcb86a8915431161581109167d7ee41e39df7251774c4a8104140680f03832014247b9858028100e0237d8dea375b74ef0081c0fb3a411d6903a7460f83207c5b65b9019c52f807cf,
0xe00680a85667b8300a040020703ec174db0460785,
0x2a243191458b73958b1044b87984661488e1d4b859f48c030e77dc350802a078245891ee61600a0403808df637a8dd6dd3bc020703ece90475a40e9d183e0c8eac3e2db03e5b8d,
0x3e9748657c6065ca0496d8bc270cc17055806c9452cc9d4fb3a46283e1802de5fc7,
0x12e036401361f00c2220ccc0b6c2df4702e55c05625c54dec68cf9390d01b43007f3645c4cfaff997110501c080641c04707048063f96fb558b60e756eb211707341cfd93466921c2cd45a1a50ae18e6ba32479d0969840080a010fa460602588c4384a2a0187384e1982e0a928208280d01ed9a8a5993a1a8401503c0e06fb1bd5f61badba7787d9d275a11c1203a7460b88,
0x18805036d3ea4056520d85132e1609403c0220c2db0b7c2e5589715a00fa46018160681f87d9d23140bcb7c7d6c61f08,
0xf15d80a06817d42828bd292c59e05ca29285be28f85b628dd002c0d03ec1796f6b205c5,
0xca42829e37d8266e27ff14047a4427485b4607f204b8a8bc7d2300c09d050cc1705494104140680f2dda342e5b2514b3274350802a0781c02eab8d8fb3a411c1796f6b25fc7,
0x694ad0ea110a4088c6389719c69561f171d258571bb61ec392b647eed0521fcd90042310e061de13928208280d01ea29664e86a100540f0381707d9d275a11c8a03a05e5bc8,
0x528937b564d5cccfc890393a8442907c3ec108401b475e6281796e2fc808a,
0x4e4b431a7f3c09f88835bc78e4faf945824fc144c5a949b2fa816b140c1675122a860e28b0c62b0225c85621f2800f0382310e061ce7784e1982e0abee1605c1f6749d798a088349d182f2dc5f8a,
0x391288b73c3071458631587d2300c39df70fb3a4629d196e2fe7f07,
0x67e7f16f1b410efadad8ec38a140fea141652cf0525147c51b258694ad103955a802310e061ce13bee1610217868110ea290225c95723989504a0820a03407971f06ac6a100540f0381717174a8aa5b6c801f6749d78470740f86,
0x810b75820b93adda3ece93af08e0e85,
0x13793974d5cccf138660b82a3a46281d82f73d2f86,
0x4e45b7f1a2cc7c04cdc88305d44e828660b82a4a0820a034078380407d9d208e7102017c97e0588,
0x14ce7d0d40b3152ad4847ecc5f3ffdb4882be140fea339e523384897cf0cdb2244525335488b147ccd1e08887146d72d5cad2e37036253c95118bd4b23cc11e53eb4317235c85621185e58247e1486816280011de138660b82afb86a100540f12898950208280d01e0e01ab7496db2612414441011cd1c330c2020925ca56ed11adce1f6749d78472dc0bc6,
0x7721188ad433f2f51fce0a7e1a834864b6d02e30c6,
0x5621793ebf992abf435048956a43046dc93b3061de138660b82afb928bb950208280d01ed99664e86a100540f038040085bb5fea62661f6748238c937a5dcb702e97e308a,
0x88c866e4b5115a99bfe40baae4fe2e633f09d050cc170543ece90441a8348649c46da30c9,
0x22f7cc94499ee6f6ac915a6ae667ae66b9a9e6f9643d024f12d2e5e4621c0c09c3305c15251774c4a8104140680f6ccb3274350802a0781c130922386618404124b94adda3ece93af08e5b85,
0x216d82ea16fa66e172ad4b12182f08df36e4274143305c150fb3a41106a1841925dce216f88007cb,
0x26f2e026a98bd190d15c4f06a2c0868cc3c7ece586839e6e680fe467b915ab9ce00b93f9b22e6e8e19861010921244c2e52b76d15b32cd77274942a035104200502a068b688780f1f48c11887030270cc170541302c1c0fb3beebc3,
0x10b6c8830b7fc00b94b7b630805f04,
0x6d849171d179625cf56ac690c1304614868ad8e4b41fcd928a5993a1a8401503c2310e06128208280d01e0e04e1f67482396f1920bc6,
0x2542951653f951e53cbe9a33d0b6bca86d2440c14dedd0fb3a411c410220400b87,
0x17d90fd4f10a52b0e338c00c0120d85a018b83f0884016cf5bc044f71a5887c220d71d5c6ed826173f1f8585d04ca0e8642801c3c0dc41e0e4ad898f69ad0682347f3640f802028602588c4384a2a04e1982e0a826058987ba8e022afc5cec00038184a0820a03407a8a5993a1a8401503c0e07d9df08e5bc4,
0x4c0c3836168b83f1005b0581f87d82f5761044,
0x29e3a5e275088520445607c1c39cef0b83ec2202f2980884102008003c9,
0x288eed54d5589e7a6b271441361e07b18c93e9b83926ba1106c5f08831270ae4ae8eba2a14190dc0c3bc2c1d02e0fc129c0c25a895e250b9c252b743ec2203c05e09011082040b149,
0x2042dd6082dda3ece90470740fc5,
0x13297490e90fd190a0071c41e10f33e6c3e0286025818138660b82a098160e0987bf173b7d87d9df0880f017858048e708,
0x7b0b62b6b438a7f00bf9f898030d1a361c6842314110690c82e830c8,
0xdb15b76087790ceb78ae9e4621c0c39c277dc350802a078944c4a8104140680f0704c2346c0fb3a411cb70c873a5d07,
0x2f5641d12e4a22cfc9b9a04a1ce90871010631841119852238756ac9448bc812ea26f26ae667e44ba6a78a519c18024032df74950cc723c2c5a27a2e0d02c004251503a1440c39c274143305c157dcb768d4200a81e251312a0410501a03cba1a346c2e964c04c0b0703ecef8471900bc5,
0x1020c2210cc42b51ce8b567a92894fd4aef178de801024d5cccf9f9751c89a043cda61e3e60717111907011c1c12341c063f656fb3466921bec70b3516861bd650ae18e7d9ae8c91e5b5dd0969845d4d74b468d826002028fa460602584a2a000038181badba739de138660b82afb8987bf173b5bb4260592898950208280d01ed99664e86a100540f0385d0c7d9df08e3204,
0x99ee915fcd2d0bc7c8a5126f6ac9ab999e270cc17055b32cc9d248748c503b0fd2f85,
0x39b54c97c97cc839cef0fb1840503f08208008a3a817040258b,
0x2125848aae1846a9e0f84883c35121ec392eb2cd3315f470281fd5296782928a3eba3e1428d994c92e5a1d26523b0c8b11400e047a2f3883c2c123f1d0340b08799f36b99e44bab88f2239a384b69984ba9844be810288a484ad924065818a067817b4007c010140210c5e030235b9cef09c3305c157dc4c3df8b9dadda1302c350802a07894104140680f070ba1aeaa3ecef8470783085,
0x54a4f0ce5d343004806c88883f27d640913d1789258808f01337220c175e096af531a4304c118521a0585d04ca0e8642801c3c0dc41e0e4263da6b41a05ca347f27e5d6c3e0080a2310e128a87384e828660b82afb8987ba8e022afc5cec00038185bb4260586a100540f12898950208280d01e0e17435d547d9df08e0f04,
0x14f14a7d8ce43f430048065aa692a198e14f51e4110035725aa147c621305255d1c3611b3c58247e148585d070a329920e876190a0071c41e10f33e6c3e0080a18096128a80604e1982e0a826058987bf173b4a0820a034078385d54dc4b85139485055d747d9df08ee704,
0x14085e3f25620213eb53456f19f9a0698780710fd7d93c528ce0c0120196a9a4a866391e162c53d34b9441144f3f1aa0d85acf139d58247e1a058a0002028602584a2a0000381877973b5bb52898950208280d01e6ca823712e144e52141575d32c7444d5f225d7d743fb9ce1a8401503c1982e0a84e098160e07d9df08e0bc4,
0xa042f1f92b1244a9f5c00b788781c3bc270cc17055917dce70fb3a46282216e73b180c003e080308b,
0xc20322980e1e063c131ed33413f2ec6b5218232df296bfcdb918a2a1187667bafce92c1032456a72daeff4b4b72ec3912ebebaaae87b32cd315dc9d250a80d441080140a85be8681e03c0506437186298374e73bc270cc17055f704c0b0704c3dd4701157e2e760001c0c0fb3be11c3,
0x2b02c7eae074321400e1e06e20f04c7b4c1f014270cc17055f704c0b0704c3dd4701157e2e760001c0c2eca3ecefb9d812ec05,
0x104857501856f0905695a236b293c1b31a05d9c57b2a3c57f7d18e7a11e951840083836922128a806055f6e9de5d947d9df73a0b84]
private def records19 : List Nat := [
0x125945dd25a4f0925bc96d25d70e25f45a256d37b44f5aa5ced045a9d76513826058381617691f677dceabb5020f86,
0xc48cd1eccc0e51c17c4a6a704a8ab93647988d12ba6c12fa2312e6262ed6a9434b9d8b0740a4bb4a143ecefb9d58aa0c5,
0xb685f0929e5f3d91e62344ae9b04be88c4b9898eb8684768fa0fc5,
0x2909a384b69984ba9844be8104ad92489eaedef623f7794e8c159d1e2f49b0284f0400e04de05008e77dcb9dad5a292c12a32d4ebb289c1302c2c2ed20d584d213184a69e08041c04b2dd3bc3ecefb9d03a5545,
0x51cef0ccd80c217a4a3d0205f117bc925dad13d5a9c4e5ab5765161769428a2976a709b9702803a3291075db50fd7d812018245a2cab3060258645dc4862f01877bc24f04020f9cefb826058381f677dce81d7de0f86,
0x27b668396305f7109c129eae4d91e612ba4be92e6bb9bcd782e762c1d0bb49422ed4e1372e05007465220ebb6a1fafb02403048b4595660c04b0c8bb890c5e030ef7849e08041f39df704c0b0703ecefb9d03afc45,
0x5379051775291dda9c26e5c0a0ff03a3282c441c6c5db55c43f4645dc412018245a3c2581f6b293c1b303e0080418096369220000e218bc061ce77bee098160e173b5d947d9df73a0744,
0x300705ea161b7a218900810231904913190227ab60aedebb6bd88839f12ac7985b79554aebb29852c05a324ae0743b1502500385439512781b883c2ece4c7b4cd02e4bbbac12290b0bb487c050e8510643710c5e0942e73bd050cc170541f6fdc4c3dd4701157e2e760001c0c2d5aa32d4ebb289c1302c1c0fb3bee743,
0x41c190785710f33e6d645de5765bf09875cec660b84e0a8260580a0e000038181f677c2,
0x52abf4350e093eb2c37d499a985893df48050c333cccd17a46020464e5d24256c9226113d0f0383e918061def60680696095187db9e088651209081a10f417cd33680f8c,
0x2b71fa1a8253e8d01876c108811b04c1962040bc23273a080f8262efaef018217b0340343edcf044328904840d06b70f417cc99a66d0d,
0x1a58b6e3084880085dbc1075d1f4681c636a0fc6,
0x3471989f19842f48c042484ad92489eaf02bbf9bda21aa7195700d0d06a3cf06a1c0869ec3c69b91fa641a635b1e7293c9a5679d91c29d6a503303a468d91a31b278a519c180247d2304621c251503a14446b8362690bbc201a89751c0455f84ca931e4c38507603cd21dc680811334c3c03832015e53a81e3f8f62622a41e7a4e19376a6284983740a040ae14c28084067b00001cb20081c064370303edce3ae0384705,
0x1a38cc4f8cc217a4602124256c921a01a3bce78391b505e0ec6,
0x758a3af4331201308dac3d0807104,
0x1af850342b7ea1415179ba8628c84,
0x6204dadb42f9015301380d9559513c5acf10d9a00d2a7060258181e01c1900a0e07e1f608c222c68fa1588407c05e8d4a,
0x1a98becd8724e84bebf90f00881073e1dbc2b1d22f8469b49e5b41a55ea883aee885031a85789fa8505142e525e2ce8a0074289ce77bd87b10aa7060258181e01c1900a0e0923f8b62107db9e0461106e2c640921c2b1083780bcc,
0x9f9a47091fa468c3c083c08a1dcf04621c0c11aedd3bdec08113078087c904d0507603c1c0fb0860b83,
0xa78753230a5f321520e4784a47a5c1e1d906cde7986039cef1d03f2a5da3ac1d1690107c431780823866184042f1aa10910032f06012623f42900a04002064373dc087c904d0507603c79ea880d2f1ed30f00e0c8057944e19376ae0180001c0c298a12c898374530a0217b01c3a83edce3ae03803c5,
0x4f61ca242f99a4e12115725791a71421220065e0e1aed1ee7580218096218bc3cf43a2d2020f8e85e3da61e01c1900af289c326ed5c030000381853142591306e8a614042f60387507db9c75c0704,
0x2801a8ca28bde8a07af0abbf9bda21aa719570b049a8e2c6a8c6a1cc069e82469b80c641a635b04893c9a5690dad0e91a3646883571b5949e0d982c2f2629034bc7b48771a02044cd379479e8f04e18384dd8c8ae0041e0141c1f48c1188709454000070e851030690bbc060806ea288a6284b2260dd14c28085ec0fb738eb83,
0x1400d465145ef4503d7855dfcded10d538cab8351cd4334f4d37692b63b921b340fa4608c4384030685206ac8d134c4d2b346cd216e8a6140423212797487428858d58254698012018245a2cab304a2a018033d88d93c100838778581f6e781784403a6606,
0x2955ccd4c7a1a81f92a16a88a94fa8ca422046c2006040bc230a2f7a0203e098a07f4489e894540e851030ef018217b034034297941c0b1ab04a8c2c0d5130fb7840bde39148661612098c2dc0e8b,
0x31c330281a253f50a0a51d97d29158519a719e04481cb54b90e04260bc0408c921244c2f3247b91e3b211d74511c6b3065e9d066b130d419d880bcbac128228d3002403190f504893c8652b43a40d586331b5949e0d99400041e094540e85103018fb9cef018201a88bca8b0340b80d0a479ef944e19376a6284b2260dd14c28085ec0703edce02f0460745,
0x353278690997d522e8a3917034f9e01b1e1234bb78604590c1fc5b1080402081cf64e71d00d0fd2328855290a9768eb1e7a4e19376a6284b2260dd14c28085ec10c5e1e6a9bc948abcd82810009fe0745a4041f0706d2440c2f2a3edce02f046e8c5,
0x59a483eac8912e9b0f03d8dc1c8362f8621abd3840e44c582446144498253d2ab23cc5e74f35869379ed0a4575979bff03a3cf4b40509c38082026ec3e0103836922218bc0614c509644c1ba2985010bd82a9795160e8170521f87db9c05e08c4,
0x39e4a4d57d4820a06b53c411322062040cbcba783400041e070190dc0c094add3bc0614c28085ec0b03edcf02f0440f9019380880749,
0x18921a669275660621171c3e0e0862f0187787d82201c0301e0445089c08,
0x2928f048aca23a870c35121ffecd368cc4411c26be1f070190dc0c39c9ae888ef14c28085ec094add129e7b4d8971b81b0c43f558780e45f270740fb05e0881f015194039d00444e2f7cb,
0xa906083a7be087ba47749093c9a04d19020050a32a403ab44c7611077a199ab53f1c82728571b547e15ba568e782d7c0565ca4d921ce993fd40b5ed54d0a060b3c70cc33512435da074651efebd28b7ebd1bacbd0d001f0780f0707d2304621c3a14443178e7018041240d0bc920d0b048a222c7a88679964765aa26ba223bc530a021094add1ed3625c6e06c310fd561e03917c9c29162608c4c0a523288552f2abcffb00001c0c1d03edce02f0761105,
0x1982364113c6a94a4decce1683004b0e0190a0916c11597a7f33b2522c4c1189800838128a80000e061de033d816052919442a97955e7c7db9c05e0ec4,
0xc6d30278a32951719d9e06009289e031a4122d822b50001070251500c3bc067b03ec8403a27c1145,
0x1513cd2cf15f1949c45e24a0e883a09bdea32826949e53c5098dd27d8253a003e0e0742882596e9ce778840201040e41a5eac363010e3ec92a2a979551179f03000038182985010bd81f97a91607db9c05e0904,
0x53c5c28ca6483a1d8a0071c41e03e02838739de5eac363010e3ec92a2a979551179f03000038182985010bd81f97a91607db9c05e06c4,
0x9a5e7e5a6326a391a75c020ed2243719021e7756c6a9c909549a16c6884d081d82cae1444dc5195feb2d4e281a8df545d29678a279a54e2f5e4416f20316e61816da6716caa5468f716badc2789e0af5abd5a53e8d108811b01b0102f08c600203e098871a073d9254bd4bb1082f3e4eb8fc29034340b1400041e03c1c1f48c0c04b118870945400007030ef018201b7c7c288a6284b2260dd14c28085ec154bca8fb7380bc3,
0x2b61f89078b556241a7125d3661ccd1e07b18c6e180b1d8e41106c5f088310d5e9c02802284e10094b0e338c44e4431793b2fca72dc190dc546be8f44a86d244250b9ceb6399c26c4f008ffb2e0500745a4041f5bcb55b1c8f30825150b69af1e855384400c1819ca527879e8c04b0f00e0c9083b0ac1c0451740001ca6284b2260530a0053dc9e0ba45b4a4be5c0970b3d450ff2f623a1440c018217b0ef16bedd0041c0fb7380543,
0x5495400ea2e0a43c036089bc300ac57257b3a716d3220060c31c33b38529487b9364f13c127878749427070b6908064497e102e06de3cf5d82e161c2a36765aad589e99c7d17e638e08a1887a14e4788a5e3dfe9ca545b9842e97b15314259002028381809636922128a80000e1d0a20c86e218bc061302d7c4a56e846b1285ce7780c2985010bd81f6e702,
0xba45b4a78292fa905c0a92a5c2951b3d3e9143d0ff4a8010706d2443a1440c16bedd08d6e73bc06085ec0fb0281009c8910fc1101181f51e0b8b,
0xa4b7c11249d08113a6048b9a2deed14a3674e0524b9cbdac789b13c0e0c8054dcb81401d1690107c8c2870751480d46c6424f2e97b03a1440c3bc3ec0a10808003d0102391a0494482f048074d,
0x4f094f0d52484fb4521d6218bc061ce402a4050200103a2d2020f918564038a98be1f60509e00f0fc1101189605e070a,
0xaf729e0af76bdbe2c778804801d452213a190dc0c02810008c80e4023fecb81401d1690107c1c1e0de0fb0284209e13901e8082202303ea3cb,
0x46051824651183d8818559c186e1c5ef4862f0181f60508413c27203d0104404607ca,
0x57bb17fc723d84e8181e72183d8818559c186e1c218bc060f06f07d81427803c3f044046a388,
0xa426609a23abdca30ac80e47459d3828569e0ebceb5658b1de2be08c02bdfcdcb84785026c1d13c5a0280e404100c80c07c0101402070e720078378751483ec0a1082784e407a0208808c9,
0x10210a924937d503efe9c3e49bb525c2ec28012b683a018805d8ca0915c3e257475a1608181ab094eca4f06cc0f8020e04a2a000038321b8187380c5ed6a44bc5002985010bd83a8a47781a1f60508413c01e8082202205e074a,
0x7a242b4844586be023ea059cc27aa5205ae823312795710d96ca8e7496016b586e0fccd93d5593d10917745e53c2552180eb27597c5a98be1c81a3a0000387428818739de030a66f8f814042f617b53c1bc1f60508413c01e808220225120bca,
0x8e4023b21fb5acb82a4e0140301a7aa1d564c12c92eb3709e0ba45b4a4be5c0dbc5c2951eb55ab13d3e8c71c1143d08f114bc7bfd2a3085d2f8e1f0041c1b49109454000070e8510305afb74e7018df1f0bda9e0de25e28014c28085ec1d4523bc3ec0a10827803d01044044a249,
0x3e124eadc0c0ab24dbc547ad56ac3e8c71c0f423c452f1f2a3085d07c1c1b491094540000710c5e030ef018df1f028085ec0fb088089422861580b87,
0x17692f7ce9b86402531c97473a17cbaa994328b4738a66f8f814042f617b53c1bc1f60502000f0fc1101128450c2b0a,
0x1e890ad211161af8087abea059d0a949e55c94816ba08975749604365b225bd5d716b3625a5820954fca989654f551092f85dd1794723c241a3a2726219c54a1ced0ef50e97cdc58609181d7c94bc57c30f8380000e1d0a2218bc0604a1739de030a66f8f814042f617b5400f06f0ea2907d8142104f09c80f4041108,
0x20d0105d21524530470202eac2ac79e89840298232b8a1275ab046c9e29497899c320600903803050491304f048412f56bd0ac942f9e751480103c05070251500001c0c260dd39cef018530a0217b0bdaa005c0fb0284209f13901e8087,
0x1702d64f5590549821cbb430b4047158c3bfd824310570018c472803031343a3382059254a758146e13c4f04b0749cc2da448f497c48b2e06de2e14a8f31456ab5627a7d17e638e08a1e85391e22978f7fa545b9842e85c0897d13c1bc2b03e008040e0da4884a2a00003874288321b8862f01830c4b5f6e9ce7780c299be3e05010bd85ed4b81f60508413e27203c6,
0x27d8b880314018074672c92a53709e3a45b4a4be5c0970a547ab13d3e870450f4114ff4a85d07c010706d2440001c3a1440c16bedd3bc0637c7c0a0217b0364f40b608fb5880b83,
0x4723d9904d66d64435c025d564f54896f76802749d4a2d259f3a563d329aa95d76530a328b46483a1d8a0071c41e0fb1018303394a759b84f13c10f802028040e0862f0181285ce778a66f8f814042f617b54007d814278039642e2088261021c6044094c,
0x1702d64425903f0721695876c8e205acc6059c228a8a4918ea738a614042f617b53a05c5f555c91f60508400e044e94102813681fca,
0x37f7c8c16a4978afb2e72f6b52154ae2c006000075d96d2ec7c4c0c530a0217b0190dc802a48839941d140e22be213784d213184a612cb74fb07c1c10c5e030ef784beb8342e1d0beaad83d00d92ae48fb0284209e00e0446d07,
0x50b5023acc097db320802a9279571d25817d70000e1d0a2061de030a614042f61001b27a05b04e81701a5f555c91f60508413c01c0886,
0x50035194517bd140f24808c084a2a00c3212797493cf6074288187787d9080807182c1144be6d48,
0x5445800d84a7c46400c4c145d13d503fa221092738425ed6608d84a2a00c7a92797493cf6074288187787d9081a01608a25f3686f08,
0x3c90a0bb44a57f6797a354900820042fc2bef9902c6a0893ccc0e946c9e294670600900c7d88f00e0c8bee8a40d2faab60f40364f7cae4afa6010141c094540e851030ef019ec201521703ec0a10827c4e45,
0x1484e7460afe472f4331201308085f857df32058d49e66074a364f14a33830048063ec4780501c1481a080645f556c1e806c95f755c93017e3a91002e002028040e04a2a07428818739de033d85ed47d8142104f84,
0x45e4f7502c8bb05c6ed8692b63b921b340408996a744f4981190c4966002c353d949e5d223443c0e08c4387428818739de033d85ed4505e2abe140fea94b3c149451f146e800411c330c21a0521f6420da04002e9f4e31c405e090a,
0x11e0fb1070061d830648cec294a095d3c5f9d6c1e806c95724c00d87e0080a0e05e517845c316ec20716d4205087c21d089c22d5f947d8142106d0201c63880bc8]
private def records20 : List Nat := [
0x25b4ba492fa6465c0dbc5c2ad56604f4c72b931423cbeaaf1eff30805070251503a1440c16bedd3bc06085ec2fca3ec0a1080800b85,
0x410f920107269d20a12793b1ea5a9fa2801465e2529f8b88424a80078381d0a2061ce7780c10bd85ed45059487d9b44686f04,
0x2042fd20d2fdabf5e782928a3e28d843a113d00116afca3ec0a1083681005,
0x15bc431d041c8d1234dce5ed410f9209a0a0ec07bf4728ee340408983c0e07d9b4086ddc4,
0x1c893dd4f7c5e40bb0b62b6486d7f1690ee340408996a71445465824680f0383e9182310e061ce7780cf617b5a0b8a059c16b6c85a3f16c1f6420da0410fc0bc6,
0xc904d021e14020e41400a83a45adddc5b4ee492f88c5c0dbc4c170ab55a27b3d31cb53c508f2f1eff308bf9a38660206103c1c094540e8510305afb74e73bc06085ec2f6a862d43ec841b40827105,
0x12682892082043d50041eee80372748b5b118fbd262de8b8b855aad469e98e5a9e2847978f7f984068085fd57edcf052543051d5a97ef0581e0e04a2a07428818739de033d85ed47d8142106d04,
0x50ade8abe21092a6808087f02089c9e9b58670f4e31340781008,
0xa7c68e51c2f1988134861254a770101c89a0420a06202f13f544dd14a4b538a22289a8cb04aff2974d86e06c3f034343fd144f45c29702643d492fa4f25b4ba4dc2fee116afcb400781c0e8510305afb74ef018df1f028085ec0fb0284203,
0x53c52a363392810c0120196d35e3c5800838128a80601b16e9de033d81f64242,
0x63802fd98030d59d360981184c147daa149537b16b7266b0ebb9bc540f02087258ec28011c5626bf6090889217001810f28030041c3a33a0059254a8d1d66e13c4f05d22d6cb69497cb81b78b85870a8f5aad584127a671f4638e04296a78a1887a11e2297d55e3dfe9ca54610ba0f8020783836922128a80000e1d0a2218bc060b5f6e9ce7780c6f8f814042f617b52f9385fed7fd1f60b82,
0x2547be8b24bd01d1537da5e10d66912630cd710cc141f1c07c6d244431780c1ec391d05f270561c4630442e088971b81b0fcbff8c4bfdaffadc37c7c0a0217b0eb27824e1937a4db935e4d3af6a2b04803060672949e0041c0fb04a0403,
0x5824d769a4dad80115824220060c0ce529ee6e13c4f04020e04a56e9ce778a66f8f814042f617b52f9382b022170449b0dc0d87e5ffc625fed7fd1f60942,
0x81085ae0455304ae5349b5c417936880abd88fda90f7599650acb4048440081c0000739c0614c28084bda97c9c034561c4630442e089361b81b0fcbff8c4bfdaffa0d5ac06424f2e93007ec0e851030ef0fb0804483,
0x1f510ce0846800982c36f444f5201040085f857df048066015609163546008387397b55ff41a1497ff06acc849e5d2600fd81d0a2061de1f69042,
0xb6880ac40f60a068fdfd4a44a5660a27652c122b2d0c028480302530300e0d5c6cc019c46306c110fc2e2ffe220c4bfdaffa067b0ef0940200454071400303ec1,
0x20d6b0124541,
0x20bbb01240c1,
0x39127ba9ef8bc817616c56c90d91a2083821ed2490841dc4d1a01404c2003c0b079e723c251187d7145421c8c017e88130061a346c1d91309c600da1f673a3203f25e08630c9,
0xa7c33327bad21be3ece743f1de3285f87,
0x521b234c8c240eb65bc6d84aa7b04085e6044ee34026100160f03ab2611a360c01b43ece746407e31a74c613520900c4c,
0x502f6c096a884a1811e6bbce1c6dcea5e5c40c04,
0x24d2101430260f302bd02143508d3634af5dc52346c1d91309cc079803687d9ce8c80a40383f25e086040b,
0x14aa56f14088671798136045083b89a3402809840078160f3ce4784a6c0503605d80f13a263b03ab2611a36058b51bea9485133006d0fb39d1901480707e46c10ca,
0x251eec0f37787f9944fa366d9d3b49edd4c9c17cc80e47b4490d220e431b45e244260da1f673a1f93b082090088100a45200b0d,
0x29e9a7cec13b4cf510c0dab1f55329851945a3241d0ec50038e20f0741801f0140bcda1f673a4e03f39e4ec0c44104804406cd,
0x4ae113dd3cb0585087435efab98945250c4fb13e58093687d9cea2f070acc6,
0x210028c0eae87cca68a440ac123002d1f8b60b06006c5c2003f2346c08c862d4290080bc891b43ece742087e73c9d962031104ac8d,
0x20b082b286bb03f73128a27cb0126d0fb39d45eacc5,
0x216028362e8c10a68b25008c0af40850d42cd0d36cc0d2b1c75d150a06440ac123002d1f8b60b06006c5c2003f2346c08c862d4290b16a37d5290a260bc891b43ece742087e46c8bc9,
0x4ef760958195186822056090464316a14980168fc5b058300362e1001f8179123687d9ce8410fc8d88,
0x155ab42029457000258560039411cea884f4c44aa86c49f5940b064328b40501c0e8040283e3bcc71be19aed3ba01b250a1a84322806e11a6cc2d972f2711741e06d91a5460609345eea44a8a9a9284ff7eb76609d1c33010308e82205609180168fc5b0583011a360464316a14a6c370362e1001f8179123687d9ce84108c7108,
0x84c21204a94f9308d1b01ce9fc5b044190118dd0483c10a07,
0x55d7818fad3e25ec4055b48803202fc6e80102760af0a1b1920b0761901407004028163bcc71be19aed3ba01b250a1a846e11a6cc255d0781b64695181345eea44a8888158240fb44a13000c3468d83f8b62246d0fb39d1904e029046374ac8a,
0x93484050c1583c0b79c8f0b17eb28d00095bb0e0d87b8fd494c169080430520d1102b04823218b50a41b170800fcc00b47e2d82c02f2246d0fb39d0821187,
0xa68b250f07ce838180ec571cc440ac121123687d9ce83a0a40381e156084124b,
0x1640a3d1cb60798f0ef0ff336aac289f4648b6a50473aa213d311135d60a9a13ff76609ce8129c5c3026c370362e1001f8179123687d9ce841090088410201481f8c,
0x46891a0467b081c20560935d290ea60ceaa650ca2d06c0e82c190a00501c711741e1345129c5c220560903e011831898400f05460bc0a468d8300362e1001f980168fc5b058260464316a148179123687d9ce841062ac88,
0xa8dbb1deefd494c1ac4c20078440ac120a8c1782f2246d0fb39d0820c47,
0x1162d1e5184add9b07e8178414c08b84,
0x14286a1e8069b6b869518244a8a4a60e7ce1c6d837468c0600d80d85a118b83f10c4016c5a8581487e05e448da1f673a1046,
0x234aa5c34d9b8602b45724e03,
0x46891a0467b081c2055644cc2,
0x1290ea088f7b2b06242dc361605c1f81784094caf1619348e84e48,
0x21118c221c50436892ea02ac1eb082f618baa70652e5e4c16d1091a5d035cf90c1ff489510b02e0e3663082f3687d9ce840060ac87,
0x4b918a13d91d10032bbcb0d2e2d1e8004a1c1b0ba24a610fce2e541a05e6d0fb39d0800c06,
0x2200d4685a0771c888fe348e780662c4610bc04248491e962c0d00d14c280840bc220403348b8212413bd2f9ae36871a0f8d,
0x4fe505cb643ac84331c0817939d0407c611c8c240c8a92214cb14084fd31a03c0982a4fd4ec0a09a42127b2d6cb311d0b8b0793d92bbcb0d0681605e111ce8400628ba1403c4820b4a,
0xa82e8759152b78e45e91fdd216d1810881130040bc230203e098340a4760504d21093da7b2577961a0d16b60b16623a17170003cc2282f0886d0fb39d0803081e38d0220fcb,
0x15bc76422a5fc3687d9ce8c2304da46,
0x56f1221573df031a392d061368a5993a1a840340ee60451c331623085e02124248f4b160680683ab0f18451c0178443687d9ce84045c109209de71a0f8c,
0x268d9a5618e9a63fa1a6ee5348771a02064435282f68078110da1f673a0c61403c084209c69c52ec1f2733669dada11,
0x9a36695863a698fe869bb94d21dc6808035274b3514b78b09a454b0a269e9a866a3d711956c6a99a467f5b1a216dd8273a422044c7146578102f08cc258203e098c279187d21c8c3092530806280840604c1527ebeb1d8141348424f69ec8d00d0a4440ac120780b03cc22b077ee094d816625ad961a5778e85c5c003802f2246d0fb39d45c0f07,
0x1486c8d123031d4396f14087f4728ee340da1f673a308cc0486ccd448,
0x246243648191a6c2a9f673a308cc1b4090d987,
0x9a8669e9a8e69bd70698c646959aa6691e8890e99726579a367d7a418ea31911fa6811f48162c608114c280846d0fb39d3bc1183807231c7141d0640f85d8d,
0x56f15cf53eb5885e61671a3918573f8b60e7484248084807f4321ca6912613b8331420423409a0d0261002813a26133d63bdc461634d8400d1a614c742c34b5b2e2e00128706c2e8f706806852220560903c0581e611583b05e448da1f673a8b86,
0x2561959605695a264895d695e95c205995aa842816e05a961eb7891064429286c049b43ece751596e868d747,
0x4c253eb58314d15ec600be7168be1e01003220560903297182848841123687d9ce956434ac81d47801c2082125f47a8e10,
0x120ec84302b48493f54863328c85902ccad542148872c3c517617daa163504f584a8d0a89f91002dc0b516088250c0a01184560ee4a3b2625408261744f9616d80905e448da1f673a5b81f03a8f0038410da86830ce,
0xc48cd434cc7682e38749e8995b52b0e7b558780443687d9ce8ae2641f007082078088482a5508044f,
0xe74ed5549acb28651681d7690d2c1122b8cd154cc48d1c454c3195811148750b80614c280847b0000710c5e02f0886d0fb39d15c4c83f87c3bc0f011090058a10f,
0x30d449da3341d330431942e38c97af26b29e8bb4110da1f673a2b89907c01c2081e022018228d,
0xb285a5541d674502c0b82b9371553848ceb0011530ca076d54430cf561e07b0e41017c0a270988c10f624ba97202ac1e9b885b9a42c1d03f6d13a0652e3697930456044521d42e018530a02102f0886d0fb39d15c8695a2bc264af83f87c3bcb14f]
private def records21 : List Nat := [
0x37a704c30ade29f59f33ea1a486216e231b86c25c8d0b0290fc2b0481e308ac1dffdb4124da1fc5b108040357930509494c2d958111487507661dc877e3e05c6b107562e02f2246d0fb39d2dc5f8e28821b40f4b,
0xa16e80a9a4f6538988ae82c0fc440ac1202f224b195e2e726922254c7801c838b,
0xfd83c6b40e0cc3b05c7305493e84c85bb0d2690b03f690241f2db45e46168652e30456044521d42e058100280bc221b43ece74571e02ac8695a2bc264af83f87c41eb151,
0x18a9587918722a990572d658152041dc0441c10f496558f9210caa89a0d04665028360ca2d186b468860003ae48622f00e283be0d96f14085c44d753eba70f9961bc6c0802c05186d2b022291b43a8fe0eccb60ee4840efc083a01a1487e129c5c220560903ab0f83c0581e02804611644ee860a89f2ff983b0957689d2f20ca5c60a1292985b1f02e3588179123687d9ce96e2fc7148,
0x27ff8c462fa5e27c4985a194b80bc204740fc03a3c0221041209,
0xa5f7552026ca3546516882075eb7691a3ac2c1d03f1102b0486d24425150431794402f2242b95a03e0fc1f011082576369d588b504070f,
0xe347278168110ac26ade33f30eb0d448cd0d4cc11820470871a1b551077558c33b022781ec130e41517c172704b68cd044c5ad24ba972a1f6307a6e104760f085b8500e214691343b1f32841ccc398d8100580a30da5eb8b0740fc2b0481d5e90241f2c2e07c1e02c0f01402308b2277430544f97fcc1ded13a0652e30509494c2d85ee3e2c48e1986130e20bc891b43ece74b717e01d1e09,
0x160f50b74974d2a707807132982044088c6389b461dc581707e220560900a011845913ba182a27cbfe60ef68bc98284a4a616d1c330c261c4179123687d9ce96e2fc0388,
0x9c96863446780481910ac26ade217b8443687d9ce8402dc0f8be042314308b,
0x9107e02a6f8d0c327200b2029da1da009a43118fe3ac01e978874fc8830f635080684c4772a0c089047604c14054301934172a4840cc784a5e3ad0bca367d8b27840160f1530280e17c909a6523908878044de158c3ca3866184c38ac43e008a740ac120757a40907cb0b81f0780b03c05008c22844e10fb0773a30509494c2d82f2246d0fb39d2dc5f87,
0x1a70783481cb5132982246ec895d22056090179120805590d2c65ceafa3a39e0a8e8cc,
0x4401101c6c10342c3e5c14d1186d510db4253ec8f3187f709a4168ee0cc580150d0143c40f206a46974f360464304ff8abd4504f8216052158240e4c3fb0fb43f3069f29d2f20ca5c408ec2310e8b946f5a349fa62540822204a2a11049180905e448da0403345590d22f58caf1739348e92f8bb0da18605d2,
0xa652750885224fa160c80a038ba0f1df268ac189102b04979185a194b8c1725b4424448da1f673a100ab21a5640e82103c0a4038d,
0xe755568ced3287f99f0265168f307436147bda040166c0a9029de320784a426750e42214878044de158c41b002d7008018bba28b944ec40b542c6a09eb10c251b51a3ac5e150914fc880b0740b8440ac1207c1e01402308ac1df75ff0c1516d13a30509494c2de44920bcc3e8d0764c4a81040bc891b43ece74b703e1b430c9,
0x39d3b55525eeca1945a074b0768ae10c00178070443687d9ce8ae0281f809022104a08233ae5080b0f,
0x7b40e88632864b3e053d176a88621c221b43ece74571320281f809022104a08233ae7e0a110,
0xb29551699d074b0140ae2e0004dc074e14427a3af3acc449b43ece74571320281f809022104a082304475cfc0f,
0x2c45bcc51e901b02adde20265138b03f02f0886d0fb39d15cad09903e5760503f0120442094123d08c0593,
0xb390e1ec2a9b8bc2c4681813054170c0633289ea96b4691e13f65382f28d83c2c9e100580e54c0a26525f3209099d439088520d3e7806c110d2ede180561d03f1102b049a40907cb0b81f02c05008c22c89dd0c151044e10fb0773a30509494c2d82f2246d0fb39d07c03c7,
0x160f50b74974d23e652f1820581fa447cbfeda21205e10018ab28e8038410220fc050a,
0x13b8d0690403e5c6ad12d009944343ad0253892e318dc08836110621707e4902cb4085e1a08c240d80905e110db04033478117cbe2fe10a143506d0054e,
0x53d13c350e10886d0fb39d15c4c811048040a08a,
0x11c990561ed68a9c091964f2a80255712fb000da0392258288188d3d13a0e231822290ea17158f0954179b43ece749913c01c050410220fe0805228108c9c50,
0xab8b01559d001233b49ffc549acab0e7b0e4c85ace06dc2efb12e74044e10f9c463044521d42e02f3687d9ce8402640380a0820441fc100a4502118f,
0x56e71a8261000c151899549895aa994328b40e8a07129c3e6586f61b5b4388c6088a43a989117088158240f83c0580a011845913ba182a27cbfe60ef689d2f20ca5c60a1292985b3e8d4dc8987d05e448da1f673a5b807014104088a,
0x2c1ea16e92e9a42c0fd227fdb44240bd5900e580b145,
0x11b189b0b0640501c5d078a7189d8208815824028046117ba182a27cbfe92985b60ec179123687d9ce96e01c0508,
0x2c49b09ab78c00c429d8141348424fa100580a30dada1c4630441b08831313ec478b83f0ac1207261e02c0f008c22b077dd7fc30545b44e979185a194b8c14252530b617be44c3e82f2246d0fb39d2dc0f87,
0x5a43b9023340261002a1a82e5d3c6698b5a543ec208ec1e0280709a1d908398f891b0200b0144c44f87230be18a90e6d00bf440fe506cb64680c3210d8020460404c62842c50b2e304910217987dc88680685215824d20483e585c0f0160780a01184560ee74bc8beb30b4329718284a4a616d80905e448da1f673a5b86,
0x1421d809456e64fb0385620c86,
0x2935b01230917b9c83b08c5,
0x1485d8093688bc450325627cc6,
0x105858091f23dc2,
0x9f82c04a2f0640d83,
0x2942b0125b9178c269ed245,
0x290ab0126d0b722f1850a45,
0x294bb012abc9939b84a6c85,
0xa532c04b9b5664c8da39984b0747,
0x9f72c04ab32604b83,
0x9f52c06a391ee0d83,
0x106ed80b22c4642,
0x290cb012c06a39368acc6108a2647dc7,
0x105fd80d0804142,
0x13ff580d7ce261609f702e6d1020405028e4a,
0x2941b012c06a39114abdcd9b43e64c47,
0x2936b0127d915b9906508c5,
0x2932b0128bcda0c283b08c5,
0x53476024fb2b32651d44,
0x14efd80907c7d81d022090150990408ea4202101406c0c8e,
0x14f2d80936909dcd9f655e0cc6,
0xa79ac049f673aac4da42955e2287,
0x1506d80905e0c4bf96e38a8bc201b4078308a,
0x2a18b0127d957ab1114f7c5,
0x2a21b0125d8db22f0f93245,
0xd14c26acd682e9e9d0443687d9ceb8d1905d1b30421a4628b,
0x3fa30b2e5348771a0200d4c6b88062101813054170cd316b4a87d8411d83c0500e1343b210731f12360401656c0a5b0988f607c397c3c5454da7a47f7485b059718234422046c130040bc230203e0983403429690241f2c2e118872b40bc221b43ece74cd1e01cc5590d4888ed1fa4a4a92de0fd1,
0x3d959104129ec4eb694e30da3c0280e040320fe23fb8ffa4008fd64098fca40d8fba4068f4a3c28efe3bc8ee63b4c55e9748162859718248811102b049dd7fc30545b442482f900aad0a8198b483ea863bfa394771a00bc89156434ac95f4888ed2a4b780e3305d8d,
0x1101c40110346c60442c61bc1461b5b4388c60884482189d3e6521b3931a5cf5621798db234431dfd1ca3b8331150d01a05c0eac3fb0fb43f30683e913ba182a27cbfeda08c4395a623d8d9628c32970c2d2faef29d18284a4a616c040281e0583c611583b1582405e448da1f673a6606,
0x1626552aa98956500c328b41b0260e82c4ca4645c54a00501c253dc45d078b229c3e6587f348627090b70d85a371b24ba82ec38a8abd2e92d88c1244085e58973dc68e4ad8581a07e2203eee860a89f2ffb683e91856988f63658a30ca5c30b4bebbca7460a1292985b0100a07816158241a84063743c611583b05e448da1f673ad9c6,
0x36844cc6fbf9b2514b327435080c6e918872b4c51878c22b0762b0480bc891b43ece745,
0xec9453f8b35a09d118872b4110b7b660846285,
0x14a8aaec95c51746c0802c511640018605ee702303a07c8606,
0x1ec92a40e4aa6997c2c0146395d45100061817b9c4341082301a0740f88,
0x1169c2602d43e760862b4d27c8f573d44f99ffb504c9d8c94094f9f09bb29181410bcc2a82c14132d3e6c6c298d3134dcd3d350cbe1351db4ae0fe8c8d2b2d8d53348c8421c744020f474e7410639e20e28caff4ba40b2e30491021601a510fa4615a058040c0ae1e2ce8f1362781c1d8e602a7e989502082826908078178443687d9ce16f062100210460e01ca7204903a5d90]
private def records22 : List Nat := [
0x27ffb687dbde4c64a7dac56a6429715a7f61b87abeb41b129fe86a0330c5647989fa85c64295ab7785490084d7a27be16dc8c0405be4ad924172b1ceb10f82f31d33f59c2c0d00d0fc440ac12690241f2c2e2880030cc709f48c2b40b008d21a3618efe8e50f11e26c4f0383b1cc054c4a8104141348403c0bc891b43ec5bc1884008411838194092074d,
0x119b200ba0a3202a480426bd13df0b6e460202df256c920b958e75887c069443e9181d0a256816010178447385bc18840084118ca01a8805f8c,
0xe41052f8151601302821058280d8531a6269b9a7a6a19a8f5c464695bd46a99a47d1688856a349ce9086c57c657810237a408099d231cf18248810bcc76ae4c758f00e0ec73243668d91a218efe8e53487706622a1a0200d4c718d00d0a42b048c709f48c118870e8512b41e02c050080bc891b43ec5bc188406cc1089,
0x10c77f42345ca486cee420d0268400a2263b18ef2310e5683c078179123687d8b7831080d988,
0x9a8669e9a8e69bd70698c646959aa6691cfb08c1c0394e41053507,
0x36a410693e54e7fddd319291ea4932312bb64129e65ca43aba028c728c4e11e8e1b0b5c5195e6e365e925c438d05d2255318248810b03f1102b048a20c04b2b42a02f2247d9ce16f434100cc0489925d8b,
0x573dc69621f0b78406ca5f84,
0xb1ea846884d31e6141d8c73ae80a31ca68d863bfa394d21dc1988a8681f48c2b40f0089202f2247d9ce16f062100bb03e104660b,
0x2c659ea27aba64fa87057f161b7a25e2900c8c0412ba421916416d901cc4a79fcb90ec322e2bb20381f4d143c07c6b321e6186a75130d41ee881e52b0c7ca9870284451f37ef130e821a073527a831170863841b08c2d1b86c36497235411e8fd8715e910f7d25b0165c60922042f31ee7256cc788b0340a43f0ac1207ae1e4879e0d288b2000c331c27d2303a144ad0780502f2246d0fb16f0621007,
0x1638e261a82216f6cc6304,
0x27f265a5b31e64268804273a0831ce68d8f076063a14039fa1343b394d2210731dc198a5522a1a02031fb5b5b1d8714657fa5d24600d1f48c2b41e03c050080bc2239c2de0c41d00e0785d09,
0x13ffdb43edef263269aaf90ad210084437a23089757a8cc25bd26128b51c259d084f7c42268260a04e3b1d24d158e70c7574fd0147298e53b8543405c06888158243e9181d0a2568c09b0dc0d87e1f00250b6c2df0b956205e448fb39c2de7807321a27e0e82903c2fc660e,
0x4aa4a9a6ec8661e5c2e1e742a1e8c261e9c0c43258e7751440018605ee719c9e04340e81f0686141083606e628068e,
0xf64952072552880bdce03a07cebc5,
0x4d193514fd9ae0d078c8d01354ccf99f6628214d61013506,
0x7e0631d1374c9f543687d9179321851d46,
0x139935d1d9909290ea5c04de641c660b82a0980c1b18e50b0640501c5d078640c0bfa684ffdd8f4b51bd604040fb03d40e5c02341eaf64a29660c1c30d4ea261a84064047911e1c2db0b7c2dd0b942e35887c1790263fe6c4680c3370c0600d826036168462e0fc431005b16a63ec040281e0583c160681f84a71700ed14888158246384fa4604a2a105f20155a05e448da1f62de0c46,
0x995fe9273bd2320b18248810bcb80c8c6f688551aa77e464451aaeee32167d230ad0d0a2000c331c20bc891b43ec5bc5,
0x17c987fffbba0280405e449cf03174610173c740a8ac8a,
0x90a242b855e156856a15e855242e84027b3a523dc109633e89da0a889fac5589ea42f90c26d0b71321848b957b510683e49,
0x242890ae157855a15a857a15490ba7b389e642589fa49b89de4a3a07649f977e225a1a6a0682b2c8890be4309b43ece70b71321848b957ab16a20d0b,
0x1434d8ab2f041532b0cfb1325620d44,
0x39d31a7551efeca1945a040360580bcfb39c75e86157ab104a2b09,
0xaa5da2867af0b82c69a2260bc221f67380e93a0310fc051529323bcabd588a200e2291,
0x5f261feba7bb369c00a0101791273c0c5d1840124b9e3a05413422cc,
0x154bb450cf5e16fd0e750358ab40ed919634d91b9b9702803a645cd1b63cda43b8d01006ab408a9644d915beae6643dc2169803e758d116190d66238adad8ec38a468d84085e1f0680f83ca98be1c8f06f0e8180962310e218bc0c0ae3b028269080786c0b0140100c100c420982a0b866d6bec484c56093b2400b80d8c08b12a2a8981184c14a183f8b6210080401a5118e11fa741e01c1d8e602b48120f9617016355e32354f444e74caf05e448da1f607e0427d87e75e0b0249328e8308e,
0x2962b15a653a57b33530811b48771a0200d4ba78e0c8e84c1505c336b5f624273a0ac12690241f2c2e321a165858b182042f0f8340780b764801701b181162545513023098294307f16c4201008034a231c23f118870f00e0ec73014764c4a8104141348403c6abc646a9e889ce995e0bc891b43ec0fc084fb0fcebc160492651d0d,
0x18d3d69f94662c62e3e7450f6005a2badc22b8ed42b7608f80ad1349f244dcacb3e67fe4c9d8c9d5191f160886437c813fd1a363b2400b80d8c08b12a2a8981184c14a183f8b6210080401a5118e11f84a2a0302b8ec989502082826908078d578c8d53d1139d32bc179123687d81f8109f61f9d782c0924c8c,
0x8b4c038491bda8a31a5047ad4e3e51a3dc066d75675fcc90c789b13c3c0500e1343b210730b0341102b04834af5de409fe8d1b00f0146abc646a9e889ce995fd90d3e34ba01521701b181162545513023098294307f16c4201008034a231c23f0c04b0945402f2246d0fb03f0213ec3f3af058124b,
0x10a09a20a4854010f9881079f87301d04a30c4,
0x2955ccd4c1b41845ba13c216a32fc7,
0x36a410693e54e0c1ff775510140341002b0440a8ac87,
0x164559133ece70b72af1848b9a89b45624c8a,
0x646256d3c947e4000399e513cc253ec8266e70178147444f018846104088a,
0x2507f11b5630c69d599a241a781ec393216b5e0a926f3da148aeb59d1e7f89b0744f1680e40432325a530a021018130140b07c33d840a340840e6d24443178db1d0a6d929f642e9e60000733ce027aa4cdce02f088051073a22780c49,
0x53974a8ce52a9043bf08a77192f3336fea90000399e51099b9c05e1100a20e7444f08,
0x94c28277221189a7f084ca418a33b0140b2622619981ebf18c262fa9c7ffb6910535361b81b170c98a9b64a7d91e6000070643733c3f097aba1337380bc2201441ce887,
0x4a27cdbbc634f60a9918528f4be640723da2479a1a4de7b42915d6b3a3cff1360e89e2d01c80864522c2652b57419ec2051a04207369220000e218bc679b60403e0580a266e704c0140fc9d8e2031088838a,
0x1289fbccdb60a98a3d2f9901c8f68918d3869e64f6d1073fcfc2d18257c28ca648e60e8762801c71078083ec051935d6bca3cf54c560f9b0100a0f942381dcf788a40e5657040cc90219a330c84660cbd2da3832bccb53fa9a8612e9b22c370c019ec2051a04207369220000e218bc679643a01ad23961704836da46257544266e70178147464e06,
0x1323204804660202e0c34840a86a3b0b6098400a0fe030540d2184f262c1d0a206af40f016079724ee4c333134c513f86765f804303c0a31854e317576b6aecd4be4bfaa491895d511002e03664dc7e0c86e67899b9c05e051d18441040388,
0xe74c69d54925a5eeca43865168ce074c43cdda0ca2301947aa90bde784b272eb277233d840a340840e6d24443178db0bca9eaec1de144e61987c62698a27f0cecbf0080518c2a718ba190dccf181ebb5b5766a5f25fd5248c4aea88801701b326e3f1337380bc0a3a30882087,
0x1f0937f095d8d3c290e1648e6288c76286d52071435b589e4e5ca397992533394f330510392002c3e6c6c64ec67b0814681081c862f1b6ad294258dc04f54ccdef0a270f8fe19d97e0100a31854e3174321b99e303d76b6aecd4be4bfaa491895d511002e03664dc7e266e70178147461106,
0x3384dc522ae09bcb1a6507f89bf87451182865143616220ea1a8d8a91f136b785031472f304ae799a72f8512e6672b248424923b1341a0381413c412f494327a7f0cec020140f07cbf18c2a718ba607aed6d5d9a9778666fc8513b817f27ab522005c06cc9bd694a48c4ae8cf61028d021039b4910643710c5e33c4b1a88db0fc4cdce02f028e8c5,
0x2a6dae80a04c0202c160d8210a0533d17380500707c1060c47,
0xa482f2543e154821df8e70c0014744f345,
0xed4c69d589ac9e07b0e4c85ace027aa5c06c6e4d94d0cf61028d021039d03f1333ec0bc0a00e0f820811020502044b,
0x590b5872700f64f57342e3183fff886d0a0f881945548c5fbc11073e24ff3f0a06d18257c28ca648e60e8762801c71078083ec0535a64cfca3cf54c560f9b0100a0f942381dcf788a275d943253ec8f3193f369220000e0c86e218bc679641a0e8d23961704836d899b9c05e0504,
0x11d9920730a1e0257fb124bd693113cf7ca5209c15313b9571423e6fde369220000e59348e585c120db630cef0cd318e20a0f180cc4d3144fe1303cc5f0100a495e765f94e3ffdb488094fb20321ba1c6718819461a8919a66238a6a6c4b8dc0d8621fbccec9443d8722f938651ce8218bc67899b9c05eeb84,
0x21d322fda249633d840a340840e6d2441f5e19a631c4141e301c38ce310328c35121ec391d043178ca4897625a895e2538b8250b6ceb2772619989a6289fc260798be024ecbf29c7ffb6910129f640643701492bb34cc4714d4d8971b81b0c43f799d92885f270ca3b3c4cdce02f1041105,
0x1095e06c28f89649081d89a07028278825e928652c1e3f84c0f317c04029257669988e12e2f9389d97e538fff6d220a6a6c370361f894fb2062f33b2651d440c86e67899b9c05e2084,
0xce0c69cdc523948ab826f2507f81d194883f8412be14c91cc3b0384f24a60a05836329a7f0ced78181ebf434020141f66862fa9d1224af8c1ffecd710da330507c411c534974d87b129e6e0e5647981b17dd90c49c328e3f1d033d840a340840e6d244190dc43178cf288db1337380bc3,
0x33831a737148e522ae09bc941fe0cf61028d021039b49133c4ccfb20e7e02885,
0x16623866a9a8926c3d8bdd370722f94be30d8be3014624e0bfb2672184c2792800546,
0x17013d55534b83c0366f0c044bc920214ad654d0cf189462f18d463b86804719051074cacca5103e19159c62272218bc2664993ea098f3c0eea3817442bdd413826108502981639bc2095f0a648760709e494cc0f0502c1b0049d97e5396e0c86e029dc228ba653c000399e266e704182290c2b06,
0x2c69e6c514944fde6c153147a5f320750e4521e0113785632827f16c42010a568cf61028d02103ae8857a19abe1602704c210a05302cf332a20a05836008db008ffb2e0507504c79e07751c0ee1145d329e0001ccf3a84cdce0831440505,
0xed4c69941e508f118c5599a1c4781ec630e45f18445f180a222705fdb2ae023fed782e0ca89401d32aa33d840a340840edb07dd4131e781dd470219abe1600a058360082704c210a05302cee1145d329e0001ccf3a84cdce0830452185,
0x76a634ca0f284467b0814681081c999f6118f844,
0xf8412b8c5f850c6ac91cc3b0384f26d9c0c4b8e219e4ccab01f52e5045,
0x620a69b49b101537099c7d0f84e04,
0x3c432b78c5599a1e07b0e4023fed782e0ca89401d1943208c76cae86ccaf9c4631581117c220c49c36c1f014322b38c44e443179d4131e781dd470219abe1600a058360082704c210a05302cee1145d329e0001ccf3a8f632b24cdce0830440545,
0x7e4d4afebb0eaa9100290b8088362b195d657d94118ecfe1904b6328840e808b6995752b59617b17665643e028645671889c8862f3a8263cf03ba8e05d10af43357c2c0140b06c0104e09842140a6059dc228ba653c000399e75099b9c1060884,
0x27132be6306c11638220c59c32ae9b3d81d13c6079680e1fc3010c8cb1a19abe09c5804dd402821131e160a07818d8533a81f02c05008ee5d4701145d000074ecbf29cb7329e190dccf13373820c3,
0x1289fbccd98d3d82a64614a3d3a8be6404429163b49fdd6b39e68f19515e9360e89e2d014072020806419ec2051a042070c86e6d83e028047708a2e80003a1c671889c994f218bc67a20669988e29a9b12e370c0266e709f93803e08c6,
0xc20ec29806284132607e2a1aaec1de1e078eeec4102241c71c9]
private def records23 : List Nat := [
0x426522d4ad041e8b9c3c00880a01a0fc7108,
0x65e3e27c14130109420994c0abca0bb5a41bec9a1969b700865af483ab9629047d75164120db6059e8b9c062f1ddd88237a07c11014034808c,
0x20604cec0550805ca620ca14d0985b89d7810611988e08e623c9085b1fcec1de1fe3c0869e3bbb1041f40f82202880cd,
0x2513e6dde54db017c9878e4c699ec9edc48023c34618a6568839877e140da304ae620e14623994c91cc1d0ec50038e20f07532da5232de33d840a340840e6d24443178ea2c8235b6c1f02c05008ee2b1751c0451740001ccb29085b1fc62698a2bf29cb7329e190dccf1337389d83e81f0440507,
0x58d3ce8a6bd18a7929fca85aa8a8b650ca2d03a58ecf3d531d65093b94c0a6f30c5e05e0f20b0142c1cc123c48b088be1113865c4c4d659c67b0814681081d646d83e02804771583808a2e800038c515f94e5b8321b8a8f7d1e8950da48a1c671889c994f218bc679965669988e29a9b12e370c0318e2266e709f9380fa07c6,
0x1760f37840f3dfc94c7f1424ee53030c564560e0cb21e812782310e65948ad3134fe1dc004029dc228ba0000e9d8c515f94e5b994f0c86e67899b9c03c0984,
0x21d23b3fe02453380c53084852d8ac52aa4fe52287c01151afa3d12a1b491440cd3311c5353625c6e1805259fc2022e8be160733ede104af853243b0384f24a7b84ecbf29cb706437014ee1145d0000733c4cc1713f2700790189741c0709,
0x948ec6994ab3814b73714c2b814ce507f833d840a340840edb151afa3d12a329e6d244cf133738fd00d08003a2887,
0x4f61ca24eaa1add1107650ca2d03a65e5977f08257c2992398760709e5f12532c1740502c3c978780222f8444e0862f03e669988e29a9b12e370c0318e2292cfe1dc004029dc228ba0000e9d97e5396e653c321b99e65d5973266e709f9380fa0546,
0x2662386108e69d788f2ec0ff1e0434eec3e82702880c9,
0x1d913b3a2a7e9996698922b4e9507186a208f3d628400a14c41866150345082e573de1382a2002655948b5925a0f016079dc560e0228ba0000e33deb4a50963058e701708203c0880a07e03a0f8a,
0x1289f36ef2a6d80be4c3c72634cf64f6e24eaa1add1107650ca2d03a281c443cc660b84e0a826108503e25e9f00804197ff0b46095f0a648e61d81c279368f2ce19ec2051a0420736922218bc6d83e059965ea0fe1dc004029dc228ba0000e9d97e5396e653c321b99e65d499b9c4ec6f40f0140fc0748,
0x7b040ad817ab6c7921b2630c2344467287c1302570434ee55b0a0444d02019292108103de1d89a1a942070283f654c27882341cf3d5e9281992bf34642e1382a09842140f897a7c2310e1d0a25903c0581e029dc560e0228ba0000e3516b88ca5a653cfa4619e65952ee2a9a9b099b9c26c09dd54409b471c8,
0x9e7aa61e6ea12b9ef100ab020043306680fe5802e4fe33035a52875148cbeb2f6cba9fc267b915bb832e64216c7f3a84b1ac8235b6c0b014023b8ac5d4701145d000074ecbf29cb7064376590f4093c329e4621ccf32cacd3311c5353625c6e1804cdce13f2701f45,
0x279ea9879ba84ae7bcf45de03178edd4410226d8eb89,
0x1095e06c28f89649081d89a07028278825e9280799653f84c0f0100a7708a2e80003a765f94e5b994f0c86e67899b9c90c1144,
0x261010664f88e4bc97bb2a67c0a02104c1505c336b4c87d8390f02eb9ec0e26b23b31a6c97559d615ba55412bb29031945a1f121d1de677af0d8b12495154cc3fe5a7564cba915b7b0c0233d840a340840eb207c0b2b0706fd2835ce80c04b438ce3113910c5e6590f4093c118874590c289a472c23d88ce23088b2241b6ceb3f8f71f42cc4ec4a427726269fc2024ec628afca72dc190dc619b2ca053b845174ca78000733c6079337385000707c90c0787,
0x27c09957831a61d668870ac762ebc345f32a69c32d68e198610113e4bc7c12428237a86288406260132841529817794336b5f60f00e0ecc961412bc0c7c48cf61028d02103ac81f02cac1c10e338c44e443179a472c23d88ce23088b2241b6ceb1f42cc4ec4a427726269fc2024ec628afca72dc190dc619b2ca053b845174ca78000733c607b3164cdce14001c9d83e4867c81209,
0x14beeaa634d943e04ca2d2f00eb3458ec5d72f99534e196b145d1ce00cc6a8c213008118922611bd4afd0c503130099420a85a5302e600197dcbca1986a1e4104bbb5a42968f5950fb06c909088208ec1e34e01828073860c09a1d8ef32b90839998d662cfa1662762521728d1ee7593b93137483f879630ccc0f11ef187b0467e2195f11859856699860f4a0f8e3aea692e9b0dc3003619ec2051a0420736922128a81d0a25904831165b60f8020581e02804771583808a2e80003a7631457e5396e0c86edfa506b9d0180968719c62272653c862f19e659499b9c27e5004,
0xc796726cf713da70397b70c3b32ba7799cc318814ee1145d000076fd2835ce80c04b33c4cc171410881245,
0xa386632d6613d1738780110140347107,
0x4fe2d91f9210920219939f25e3e050108260a82e198c1d3cdf62fc9487f197522b770b3b1c8f338308d3630a49e1e0167708a2e80003a765f94e5b8321bb2c87a049e194f2310e67899b9c2821101101401c5288,
0x181825742cf0ae98321b99e266208a08480445406,
0x7604c3fbcd18a27ceb36634ea64bdcbe640ea1c8a4088f06f0ac665467b0814681081cda489b6329e05e0f20b014494f709d97e5396e0c86e012aaeab74650b40e8ef5c5ab21805d6b3a3c8719c62272218bc0f9975c73384d89e070766499976645965029dc228ba653c000399e266e70a08440440506,
0xde07f9e69a36319d710c69b2b69acd58711e07b18c560e41117c22270cccf55ba554f0328bc1945a1e41d05877a8298b24a7593accbaee0300d9d8e4799c26c4f0383b324ccb8cf61028d021039b49136c1f014023b8451740001d3b2fca72dc190dd0e338c44e443178cf32cacc8b29e4cdce1410880885,
0x7384db1c27b70070fe11900a011dc228ba0000e9d97e5396e0c86e6789982e28208c4,
0x2ccbb24840ec4d0381413c412f4943336cce83c053b845174ca78000733ccb29337385043,
0x4d07198fd934642e1a84e0a8400994c53f0c4c0204649092261c699a3c0966718406b8160138481a0939bb1c59b40ed0,
0x2be14b65814c20a388533858507f879074bc2a9af01e0113785623f2cd09a0252ae00522918870000710c5e07c1e02c0219ee52582c7380c52cce37fa1013f35c0441182c02709034101a4e520dd83e1c503c0717,
0x15f0b065e4147102c280f20e9785535e03c0226f0ac218bc0f8a4b668cc23311c65f6ea0101611adb67508d1f0a36095f0a648760709e5e80a290ead4aecb69766627e4043411192108269305094c3cf5583819655901201824158020d02820928078883bfaa47013d5189002e198f667ca8d7d1e8950da488d45ae232968fa46057f6391e6104a2a1dc228ba653c000399e266e701104503c03c6,
0x2cad94275626b2781ecaa69941d140e221e63305c27054131f8604041649216e8deb34bd410c5e07c2bfb1c8f30825150e027ab5d069464d4670611b784611988e32becbe948756a5765b4bb201f25fd5217098284a61e7aac32cab20c4cc7b33f751c00202c235b6cea3d8cc49a48ebbec12be14c90ec0e13cbd01484134141049403c0900c120ac013b845174ca7800070c04b33c4cdce02208a0785,
0x10502c2c0f25f1784115e0088ac47e499924899302098d3ef51dd669cc265f5d2330a4095d1c3ab0ad4992422ec4c07626834b6942070285d94c278826624f3d5e9287516411adb60581e0280477158ba8e0228ba0000e2e167a8a1fe653c742899e659462403e4bfaa42e198f667c99b9c0441144,
0x4ca3e043a634fb44385e6548a3db5867b0814681081c862f1b60f9c04f559a9d83bc289dd64ee4c335dadabb352f92fea91002e062663d99f3134c515f94e5b8321b9965029dc228ba653c000399e266e70110480fc0486,
0x87477a9698b329596e8300f548628e4c83356eb2772619aed6d5d9a907c053b8451740001d0e338c44e443178cb28c4807c97f5485c331eccf989a628afca72dcca78643733ccd49337380882409104e1f87,
0x70a095d92f087655341c0e89e65e536292e3c122ece123d487317cfa0b05d0140b0f25e1e0088a43a99ad0c86e218bc0f80a011dc228ba653c000399e7013d52e062663d99f66a4ac3c1bc266e701104801e09c6,
0x158bc017b1a63550971c02035c03ed946a4c93950cc3e1b630030cc,
0x239320023dadfb2a4b8768500749ddb363f352c7f3d5b3079e5b689902cd771c81e0908c83861a9d2a0457a63635104767e413080141e6e060a81a3b108794a6185b03600b93f8eb28461da772cbaa6031294de618b35e783787d230b236c1f0780b03c053b8ac1c0451740001c547be8f44a86d244322b38c44e4431785c1cf5143fc3a1459643d024f04621c803809ea8c57a11077f5485c331eccfb352620988e62698a2bf29cb7329e190dccf32ca4cdce02209003c5,
0x1e20fe656cb6c62ac213343c0f64c6ef01c826293590030a55b59d8296d52843caed14c5c8a457580475093b965d53030c4862f1646d816029dc560e0228ba0000e2e0e7a8a1fe1d0a26595007013d518af4bfaa42e198f667cc4d31457e5396e0c86e66a4a61299ffc2a35f47a254653cda4899e713f65c0a0266e701100e1440986,
0x33e4bc041f0490a08de884062c8f45ce031044038e28270f87789,
0x3ad0cdf605ca6d85413336fa472c23d88ce230890622cb6ccc982cf45ce0310280880701a04e1f09,
0x98669dcaeceb5b5595d8300ea4cb69d4421485b32fa7f3372cdae2ce21dea503a8235b6c0b014023b8ac5d4701145d00007438ce3113910c5e32ca31201f25fd52170cc7b33e62698a2bf29cb7329e190dccf33524cdce02201c2885,
0x33e4bc041f0080a0a45884132636b92772619aed6d5d9a91d4421485b32fa7f3a8235b6c0b014023b9751c0451740001c5c1cf5143fc3a144cb28c4807c97a5fd52170cc7b33e62698a2bf29cb7329e190dccf33524cdce02204e1f45,
0xf10cade3156668781ed782a9a7f9f85a304af853243b0383c3372cde9b49110c5e36c0532cae027aa5c0c4cc7b33e65074cddb3661f3b845174ca78000733c4cdce02209009c5,
0x58d3ce8a6b818a7930eca6f30c59bf29fca85aa8a8b650ca2d03a66ed9b33104c4719ec2051a042076d83e7708a2e800038a8f7d1e8950da4899653134c515f94e5b994f0c86e67899b9c0441204,
0x163dc5e62c78c66c58d52bbebef9a963f93d97ab660f3cb63e7744c81663903c121092641c30d4e88af4c6c6afc826100f370305476210f28fa460742883c0581603178f135ba840868d701104423a1086a3688813580f852078f094,
0x1bb352b68ea5d8a4303c22d8938d3075e8bb04340502047e08523e440273fa200c,
0xe8d9d261ec69ec097bf7875148113c0bc1e416028582f8ce2d54ca1945a075da2a56b320391e0de158cdca18acdea60a1298ce1d04c03647dddeda7600a42e4f73f8eb59d77478611aa09b1852411d84f0f0030500e70c181343b1de657210733382cd48cf61028d021039b49110c5e3a8b236c1f0040f014023b8ac1c0451740001d3b2fca72dc190ddbf4a0d73a03012c5c1cf5143fc3a1459643d024f0ca79188733ccb2b809ea944ff25e8441c10f95757f5488017031331eccf9337380883,
0x1e2195bc62accd0f03d87238990318acb5822548a4ed0ea011dd6d4bf6122ecebb2f05c048f8f2da6544a07317a4d9760e8b027b70303cb40501c3f860208064671fe4702fe4f56a4400622e198f667e760100a0f97e7714e2296e2e994f6d800038321b8862f19e266e702,
0xb2b7c42bdb8c5599a1e07b1c44cc071fa7ce2405,
0x6765f8fe153b705b80473a0321b99e02804fd9702803a2d2020f8998310462644,
0x166747e0d8b84f55c0b59901c99cd672ef0549379657fb4ff1ec0e93112d01480820369220c86e218bc6783e011d629154838899831088070070143f408c8,
0x142ed2bf2a93057142581b80000e1d0a2058780224400fe8103e022104f04210463a86d4e,
0x150f426050420b0501b0a6058047a20c5d81c574420c6,
0x58d3ce8a6bd1867b0814681081c998a43ecffc4,
0x4a29634fbccdb60a98a3d2f9901c8047fd9e65c10bb6544a03c3e80e9bc050ca8b095d0b0641674c6c18ed0b36674362e2a4bf8883f031a5887c3912dbb421832e46a8a8caf1038c3f36963f88fd1914b68799c21204620089e272b7058db7853dc5328caa92a198e47867b0814681081cfa4608c4384a2a000038321b8862f19e0f83c011fc8d1a052300138669a1060b82a2660c4200440380524a139090158fb1d229cde94b1b538a9792,
0xd485c5fc1b0a2e3f2006c21b89713307a97c3,
0x3da2a41d1e125a339f0110c5e33c1f3ac4cc188440380bcfd0144f408c9,
0x1405d5642ec802a9a61e01c1d992c282577d91d7676cd2b52087caba1796fe4f56a4188b870836168dc3d1db24b8871a081242b446101abee284572238ccaa963fb282dba2c508424853d02058d1f81a17058180960000e0080a8d1a0a4a866391e128a84cd5eac80660b84e5c8742899e8282a2660c420044038120daa5e3a40bca,
0x239320023dadfb2a4b8768502a5088a100fa7e1222887,
0x129e4a7f6754a85aa8a8b650ca2d03a677d61b1b02c053e842ef52bb2da5d8c0f4c0a6fd899c53074f0308dbc2b0aa30a54ef698780709bd1d89b76489afc289a7095c00038321b8862f19e8883e02804759a0520fe2d884022dc9a1064cd4660ba0a0a84e5c9c04f57e4bfaa42660c4200440386d4e949381207c0a13c044094e,
0x45a709271b506eb3486f5475c6fb1c047075ce478242dd03e405600225a4160a,
0x5145118c31130c3b6a8c41e01041b05a14f42c065f1405390ca1745a32a3eec24220060499e3819f66784c4731346025802078047ba346ca823611a42b6bee32962dba2249eac80742899e21008b72684193351982e8282a13972145e087cababfaa42660c420044038120da9d249724e4fad15bb0240f8142780892,
0xb3be78074de168ce7c04cf2b809ea90c5e33c1f3ac23088afc652c7f16c420116e4d083266a3305d05054272e44cc18840088070241b53a492e49c9f5a2b760481f0284f11,
0x1428cff108be8675cac050888b095d0b006674c6c25bc1242cc8e125a470709648d72594faf65750cf66748d1819f60874364c8c2272e19e70000e888020280468148a4a866391e128a89d8c515f94e5b8321bb7e1c2e506b9d0180962a3df47a254369228622a3f8dc4b90adafb8ca58b6e88927ab2021008b70b352cfcb452d2cb512d5cb839ea287f99dd1d0a267a684193351982e8282a139722660c420044038120daa5e3a4050a]
private def records24 : List Nat := [
0x2117d05602916058ce98d8859c0c3118c5631984b2caea19ecce86c220c4cf49b897215b0c57d157194b1fc5b74442124045b859a967e5a296965a896ae5c1cf5143fcceebd534266b9020c3305d0509c150b862da840a2dd840e0001c3a144190dccf014022e4d02904cc18840088070241b54bc7489,
0x109650b3433c0f956044122548829285048,
0x19ea282e15fe3ef41a03e7802446589c71c6,
0x2633396110e4f0218a537de053c9fe653fb3aa542d54545b28651681d2c770e151ece3e8c43d1394a82217c9c1b49110c5e33c07c5702201c055420442669d8412123ec0b8d,
0x14474f0d4d75090224064e0991f6104081ef88a504120c,
0x249c928e500927a00089ee00889f6003a7da2dea73a87fdf4340998ec69a37a9fc800b227fec70b70df1f0280840604c1505c336b5f60647dbcb888e8b820b0b01f9834504995e62f9ffeda4403c0383b1cc051d8141348403c4400c1815ccf9c3512334cc470971b99d554ca1689ac9c463044601ec3917c9c1d06506c310fc22094e2e0040c41782202a8282213204a7d8410ac0209c4d,
0x89823354821b1c07ac0618a2f1a017ea09cfd312a0410d04c63682b10602230c7,
0x2795b212c70b1924c8fb2708ea0c4179121846d09,
0x1328ff30e8f17ed21a892f066b34663184b8f6e20dc1cbacf30362f8975ec8624e096d3a05c0687e8aa38283cda488862f0c4d783e29b466e1be3e01781036a111380313b40548,
0x2563888ec8a88aa87f928227b815e05c8152c6292864a2b14e27c89f7f0226e993ea84c8fb4751848bc5,
0x209206a0313c122f42b2b223c1002a0140901147,
0x97d530e59b0bba782742784b78a77a737d648c40154042a4a1eb4c99af68d02e4eb38cc520c17061abe054351d81d16013080141680a0182a069010403c1dda8eba46a3738c1510e01f0780b03c021d02e0342c6b3fe7cc9a56a410f97fc3106c3f1b8973842d0b0d950478dbf5290a0a0179c8f094d82007740000710c5e1887da3aab207a8b817b9e36a1609,
0xc590c278fd625523100552b8b0370df2f0a6514c7c3481d0c8281dc50038211a01a3883c04c20050c9489d131d8441e9a03024d00800071881f0780b03c050b80d0b1acff9f32695a9043e5ff0c41b0fc6e25ce10b42c365411e36fd4a4282805e723c25360801dd0530fb4755640f51702f73c6d49,
0x2322b80e0683c050c949d8441e9a032b245c478731564801002a014088ef1d73d1104474f,
0x22704cd30183c1dda91a824d02f94ac29870284451f37ef000821a072b230cea02c0f0142c6898230a46c234cff9f32695a9043e5ff0c41b0fc6e25ce10b42c365411e36fd4a4282805e723c25360801dd0ac81ea2e05ee705,
0x132e52db3e8cafc0118e31c6310c5042100720bf87c36c6d48,
0x2465a04819152920b1fa35042368630fb41d84630a5acbb6cc110b,
0xb0091ba126a30dd67769588524628423f287e8c8091341a038030504f048412f42b250d05d6d6c194e64a8140f004b71ccd4c27267e4a488179034a8102f340e3f0342e0d0350983e020373c883054456895960030cfd017a0679ea27ab8e057195ba108da0803181f01f9f6565075ce42345c0bcd,
0x207681ea9d681f61402022ad894d801ce3804245c110730480b036c7,
0x15ca7e4afe624a150208ec0a09a920111043408118922604c040742891007e09cf00e61860ec6,
0x500b4b04cb93f8ee0cc4b60e74d02103fb100080fcc6a4afd2e9521729fa624a1502082826a4804443cd03ac10d45147c0403c01074289104ab5a110781632c4ea03f08c09c188c397c3448,
0x297babcac8200750e45c088521e01b044de1805604aa10f8c9f174cc90ec65755ba3285a0482647da3a8272a8a945608240803cb,
0x13b900b340261002a1a92c34ba5720f0161f12ad0f3c39d210080401383a0620fc61cbe9843501e04438c070c,
0x71ec305e729023b92af340401a96e70992d5044dd2040c3c0584c1f0103e9181d0a2440240270740c43e03f1872f86f03c854090c,
0xa57ed0b82c9568e851220b90270740c41f8c397d3086a03c038110b,
0x2141044d251243436087820ec92b4335f017e8d01866c08c076821665cb426658ccc97683c1f6898120230270740c43e1b407e30c9,
0x54114e84e8062308fb00f4051d41181102e0bca,
0x1484e7441c0503f0400891d06,
0x875fe21be9bcaa4f35ac51eb81b06ddde1b42ee944e9166d440ae41c120110400280484907e7e422cb,
0x162ad03b5035113439c5c116fdb688ae6be9ce2b31149c44,
0x170137fdb88618845df192da25798a3dd83bc28a58d36dae6be85739c41c12159822080050093e70fc228c,
0x10e90df281525c2d69b9c09c36e29145dd688f36689cea29022288cac286c5739c41c810242b30441000a01212403cc,
0x270115751747e3834ea000c31e07388382405845c71c7,
0xa18a2aff50816a1e6c2174742e8be1602b9ce04241c1202c04645c2649,
0xd4cd1497cc80e4d169e0de237a7f16c421240434561f2c8866af8583a81a050412500f33260030c320384f2f40502cba031738109070480b0acc228400288b8b,
0x43a437ca054970b5a6e70270db8a451775a23cd9904e2a62f85720e0902583f04004422c8,
0x11006a3413a3b96672b66c33e6c78cd01f04e6044,
0x10502c2c0f273178123de0122d0d01f04e8144,
0x2ae100002c0ab01d9721464e1d4520221048402320207c7dc7,
0xb65412873d8205f6c1fba922042f3466938915bf9201a467e590f2c55b408c3dda13c2f4c7093c3c00c0e0603b15c7325e2010780504036058221d45244cad304cf309a62221452cc9d0d4433918481a0420730c0c50c20204e0f8fb18c7961009,
0x919f96201b0f7e502115b3c7cc3444db32cc9d0d4631b438d0886045,
0x5021240d0e73ae1c2,
0x13c4cf0fffa4440bd2753efcae0303004826080060a814010160083e0b8b0355c665f2324d5cd53379289d58ea110a41f06a89858333cfa3534fd30885f8c639d05e44c16a905089e9392a5074808e,
0x293e95c1005818028030080118c27dba9c7ffb687118c11347e8d1806c1301b08c5c21843064802d42e38bbe325ebc616cb9792b1e12ab0f69e8a6fa02eb3cad5103e2c43544c2e0a43f31c27d8221b42fc6306139d05e0b49,
0x1170c5bb16d42070815824d77bee491ef171c201b02c3ec6d1cea124060390c0480789c0a,
0x478071a61d9a0199924ee42ec28c452a82a575cc3f4a826818c378b00c30cd27d860fbf7b2208aa4a657e9a849829b135d3704a10fb400038321b858129cac388c60885c0806c0b016028122b830018026384fb1b407c109ce82c05e80d0c0310744e0c,
0x2c37be4787ffdd7494a098e17f2de244188e6c7bf809f588f35220031170235ac4296343e1c4630442e097e1007c0b0140915c1800c0131c27d8221b42fc669ce82f6ca80d0c03141e4f8d,
0x2c7bb0f7bb0e027fc954d424288b0536348a9ae9b83e2c43544c2538b8100d81615c1800c0131c27d8221b42fc631ce82c05ed9501a180624e0d,
0xa346c7249d5b1abb46883819637f26aeb78e44441af8c7bf809f596152200d239701b77cd2495c1800c010726b10d5130fcc70e343e1587118c110b87d8221b42fc668c639d0580bdb2a034300c4d,
0x11a8583d602440d85a42a4a2e0fce818394016c6b9845f3871b1607e3ec6d1ceae705e0c06,
0x688769222a54fb39d3690344,
0x6ea3c0ce0263c8aea0ba011ce87a2271d80311062646,
0x27e0b4b6518f90dd7040deacf18df7d40e024c78e0e7818e17754a07035c453a05d004373ffc0c424022760f4441ae75640502c1162020b8d,
0x15b1f23f20816989d161a536006a19a90a338f0f0c012ff818848044ec1e88835ce039592b8028470c,
0x2b63e47e4102d24bac01fb74e268bc80acb40484400cd2a804ba028160d8023dca40c04b06437180971b9ff307b22031090089d83d110607016138564050b,
0x20e0ec4f3249b332f1e06d67202e5582402203aeac411390fc4cc9,
0x1928fbf48d68c9a8ce0c0120189e0917a1582439d3ec6d08f0272800f41f046074114c,
0x15bc53eb63dd62179859c7bf4c31ca690e43b98573400c100c920e74840227c978f814042090e74fb1b433409c201c50f80f8ef044184660e,
0x2c26fe545201ab3119e9d44c35080d2e84873a7d8da19a04e100e287c07cda9ba9de088308f,
0x82497980ce11102d0dc69a08dbbbf70d2869cd7774304944b0e08834bed2d924044f92f1f0280840604c1505c336b5f638850075961690f32902115b7b6e93c3a0862f5474118d1e87c010780b041a472cf02f0790580a008241b654104873a7d8da03102809d078402807143e03d07c264f,
0x3781fe6acce8cac3ab06aae958ac7845553c0ca2f0521945a1e475074162652321400a038e22e83c07da6d349e1f0140204aac1044e10f97ca5ee8c41b1b89704873a7d8da03104e100a01320880f44107c54a06cf,
0x15665587bc155d3fcfc2d195833283ed369a4f0954227087cbe52f74ac089e05e0f20b0a43a92f108182188363712e090e74fb1b404e100a013207a2083e2a54302b0e,
0x10491d701989d63846e7182a25640388f048044e74fb1b45800bca,
0x97c9c2c76a1c8c035962c77ac38ce300c4268b390acc7084844388502b201ca945128473a7d8da03c4ec448b]
private def records25 : List Nat := [
0x11d0c7490a8c8411d3c2a921248470af58af0acc85945e3080316e5ea0dc6,
0x162bc861217d178c22dcd444,
0x52443ac5e58bc0c68e42214680781001f35005ed9c6,
0x11d5475b0abc8530ad485b0af48630a9c8471d858ad45e5b9a800a5f60d86,
0x8152c62817256a81628ac611f67320e45,
0x10e8a0329704caff6188486192d3815415c2744,
0x2bf4eca71f42196c52e4e883a5248a0891d05,
0x8d42c1eb001b0b45c1f8802d85015d9085681045,
0x23106ca1c9b8d925d4101a08807ca01125640f47,
0x2da1c480a98cf60449888881924272e5e53a20e0884e0202040fd1d07,
0x8e0c56b24e962a7d6653ac495e8bcc868d14c4cc110201f684309ccd11207c6d0bb84897e0bcd,
0x770d8931f0282449cbfd0892340b87e3ec1024403151e08ce,
0xd7dc6215b4b7445b3d4421259001105215e27054be160b93400001c3a1446220e0880f00e1c536a7487,
0x104902d01855f50e5271601a791a8644034110232b25705011711e0909780f814082aece,
0x41240b406157c884d3d3451a75a85db9c04e0be58ed9df1806b2c58ef1870f6672246221a218f17192e726113c33b84f295d021f1a6c69591024b091423d08bfbee4b6808dcf01409caeb2b8caddf81137d50ad12b2d327848027a20020e8b48083e421070440781f0232b23ec03a3aa844ec0b4188231c4f7d0,
0x80c0911130268aa30a17bb1e360682203c08cac80723049c98c8f0480820bcd,
0x8e47b008f9a14977814aa9bcff9fb2e05020e12ef90514137eefc87,
0x4723d804789142b869a873c5f5e447670291ca45848fb75ba6efd9702803a2d2020f871b6b9d0182a241c110232b201c25c170e20787d83e276046fcce,
0x12a34f7d7d1a8b7a03a2d2020f90709781c0c5f20237e504c8,
0x2eb350e524a4454a9b4d47b51b2a0e36d73a0305447dbadccd3311c631c4141e838220465640384b82e1c40f0fb07c02008cd,
0x13ca7e04c9f54678f5ba20a092a549c48818c0d05f1d44,
0x22909ddf7434f23f4882c214787824030482b00484134141049403c320384f2f40503156411417ab807c8b87,
0x503d488a955670342,
0x14b5c6a4794a4b1007429552a32d6cb8b296d0213f4d0275f1a2f2c03c0587c4ab4a4740f59ff7085a60050ff211a361fa8b8981193ad131463bb5281129b00d0129a8ce0c00609056156c024209a0a0824a01e0621141fa2e04e0502002d7f2838a,
0x422291e03a9784bc4f21b02c051a992985c4299ca0ff03a5535c0db88618845df192d3e94bbc3e010642b0f06f2e6be99ff7085a60050ff211a361fa8b8981193ad131463bb5281129b00d0129a8ce0c00609056156d002e0620dbe2e99921d81c2797a028c00090826828209280781884501e0fd170277fa0b48,
0x72e120dd2d212d7d68f004807e84106c5b084820c54be03e200c,
0x196922b4e74cf7d11a9d641ccb133ccf00489f60fd0820d8b6109040803152f8c,
0x2c64c44db2b38eae703,
0x1928fbfc081084a220901009983a08d0f4fb1080b0710a,
0xb78ce59e03932097bb1a697d88c27f16c42010d519f8609754035e1ba1107f9b283719945a04c36ea6821d05422c8f077ac39bf0afe1721460e70d8b3392831c3327363b69d59310d723c646b4953257b0c03393a0c224f7a4154ccba19e3f2e4f70902eb2b81b34b29809704b7d484b4dfc4b2fc9a907c0102c0544433d840a340840e3012c4621c6d244251500001c3a144431791b68cb000b6e972d765b4bb1f1236058190dccf0400a1600240c0c4240400281109982427209d0203a41a1f8d,
0x1c785ec31859729a43b8d01006a4b45fcb3a3c4d89e070766499970d8b811aa44ab47c132fe3efebaa31f29aa083390050c03c0780a2310e0c86e0c644030e7582b15bc57515ec57f6391e400d29f8007021008308cc472e89290bb9f25e3e050108aa57160080000386c388c6088a43a9aa588a12128a86780c0982a0b866d6b48120f96781783c82c050b001016062120200140884cc1213904e0e9069f60b0470e,
0xb4be45689893888c0d9a75ac5da40a0e09100e380cd53e590f4093c0b1b300041e03c4621c251511b0207ee3056801a53f000e042010611988e5d12521773e4bc7c0a021154ae01813054170cdad690241f2c0b2c0100000733c361c463044521d4d52bc0bc1e41602858009114240c4240400281109982427209c1d20d3ec160d,
0x4fdd49c62622b440697da5d1304604372c04461e9220426a7848158e122006049aa960ae001c3dc9288442ec089f25e3e0aa1415c1080c0982a0b866d6b48120c020f01607a128888c4384a2a0000399e040d600806ce58c23311c388c6088a43a9aa5781783c82c050b001018848080050221330484e41383a41a7d8c,
0xb15a7eaa57b33530b73ac49f5bc499999a090100224fb0f87482118a1846d0b705620c0f8f,
0x14ece664515a9f3d1d76f058fa4611e51d0a23b27e98950208280d01ed90481d235ae59e05e0f20b0142c004a29664e86a100540f0188480880b10802741b1f5a947675cd5c238803680fd0,
0x143e48a9b791fd49c45a6ab488008fa4608c43826030163b27e98950208280d01ed928a5993a1a8401503c0621202004405809c3e04720292c0e9b407c448e,
0xd1885bcd46919c8eb8600900cd58b55f5d5fd521701b332ec90ec0e13c9b4796727fa240e91496b476795430504deb1c4e0868b0da3cd92b9ef5f8cec90e341155c9255100417c5261222db5567108bfdf18c56184111985223875354bcb3c0f62f07c49e43604016028580040b03c050083012c251500001c190dccf3ec24fc0cb00310901000a0442660909c827074834b,
0x45a70a8cb526a348ce475c30048240225ceb49600272024708,
0x3946558a5256f50c0cbb1c2d23cd92007411102b720b4049ee5d0253604482110745c0f45,
0x1a4b2aa1b2863b1447ade6101971608815b905a024f704a6c08904245c4244,
0x247e9f9b0f11c30211ae46247e48191a6955fa1a8244b3c3fd4c4cc12022040368108611d03305b81e4bf37a0b8d,
0x52abf4350a62661846d1a896e97f0a46,
0xa7b29fa95de5868440801081e1c63a10a07,
0x1649d75763f46a1010ef15350f403c0886d0611d28520ec3f36606211ca,
0x29819167b27ccd1dae459d8bd902c46478090091077a12ca4b492df8d12eb335307212fa042eaed60a484ad924db118870e851139b3514b3274350802a078110210401840c5d707e3ee6d0361d210011e149c607c0ed1,
0x5ab93f74060844791703e0744746,
0x34f550d0398d3160ba00007138109d71f71008385,
0x2628adf2bf1876a71862b75182c15d3519d2a5e24942344245,
0x1b6aec1135208be43195db388bd74c2cfba1a0881003f48504e1f48,
0x528937b565b9d357333c214fb100748c507e0f92f88,
0x529362d4ad32b97d0d40939114493f114cfbc712646d01b0325670a48,
0x10807b8500467d054c1510881001881746ed6c9902f07c1212117c480abd268360643d92,
0x1ee01fb1a0d401055c15962adad10881001881746ed6c9902f07c1212117c480abd58a4d06c0c92,
0x20ac89ea9cf89fa15389dad69b8d0881001881746ed6c9902f07c1212117c45c90157ab149a0d93,
0x10d86269f5a21fa032972740881f9074742801006,
0x14aa5027885e430d81110344073b83313410c7231a3d04e1f9178c20787d8c003a73a6f8241da08c660e,
0x14f7c5e3e9024612a9568ee3403f1803307782403c0745bc8,
0xb15a7eaccc95ed309f1a7ba951bc4d6dd1c66184041085b1307f08cda21880aad4f635ae988b48771a13e4bc7c0a0214e9790652e0270881f9178c2300340a01983bc1201e474270838f,
0x2920bc9568f809c189800860fc5,
0x1af0f2cb82c81814440d34d0ca20b206e116d309270c04b8dc117cc61048690904804480c9c1fc0887dca,
0x2030244423ae9a2a1434e980971b830544088241385a4ac88f044034ae89,
0xb14e320cb905c93d8546404d8128ca3a144625e9ac51c661841201e44e36a780221c63881009,
0x6acda8f04ed472eab74650b43012e370110481847d89c4751040443e09704e2b0c,
0x6506bb7e741341161a796b8dc42803a6b9dae50227c08bd2e7d9d2913ba182a263269a9b0dc210b6a5b8c0f802058110481847d89c475104090089b50f87581889708809d0]
private def records26 : List Nat := [
0x535f4d653cf3283a281c46b8da79ab1ae53c0f602072068e85b94e5f8c516b24c4d840c475301c131054262ecc3b4c01b130c5ae908bcc04b9f6581d230be4463269a9b0dc210b6a5b8c0f802058110481847d89c4751052525481136a1f0eb03112e1110,
0x28168abec24f80d010081dde290b4f2940cd48519c8eb8600906803050121042b2502addd025361220c1510040f0220908b8a02d2564ae0de9d6062114b,
0x2626988e6289882bf1876a71862b74f80d02209020a4a4a93ac71c7,
0x52874e4c00038164cc45c0c04,
0x2203881a1988a86808035359a3305c27054130780b07c9f67681887e97c77c7,
0x6788105287846cb10c3cdfd45cc7824a2ee98950208280d01e06211c0bb8d19230c6,
0x22ef8b83b72226e02076aa6b1567b281b9a28077825f67f99941d1418c389c434c430005079545e01dc621766268de100b6312017f5485c158111487552c5b1080418466238120410ae0440902113e7601f0400173ec1fce302740826157ab18266d55,
0x2c95ade2d7b9b4d4bdf57325e6e10b4d95040628240659fba49218ad1aa3fa0418627de98764569883f9188e79b989b9618a30f2fd0229d3c2dc1f009033a431200fe3405be8cc17054130180b5fd5217005ebc4d7a9846623812041031088325c68220481089f01c07cd465487c08e5b80b9f60fe0b95,
0x13d9c84b0aa42a70af42b36b55915144c555beae694854d3e145053bdf923d2fbe248ac020220685c161af9308cc2911c3a8028d085fad9e26bd53ebda2fe220fc0c68e4b406a100540f1fc402a42e02408206211064b8d0440902113e0380f8be1399521f02396e3ec1fd4,
0x66a4a04ce3efc3004855b129b00900f82303a45c4706,
0x16e1abd748b5b6a25b8614bf3a913c6,
0x5c65c98ac81061982e8284e0a826058b958a0b911d0a2310221b53bf0f84,
0x2d40a146222ac78044403785634ca77a19a84e8f00a038100c80001c190dc620140209c33340a438cc51fc5b108045b93420c1705461199476b00f82204002e1f8da8313a4ff54781f27208cd,
0x4145d02c4b94f2292bc11c72e11b400038321b8923f8b62102204002e0941621a084ec2441bc5827dcc,
0x10890cd2b0148b02c674c6c31044430ed32930b58c96c146b11aac6a71b9c6f509bc269098c2591bacc310000e310c23328ed600413866681487198a4182e0a82605842140f86f9b80956188ab8ca58fe2d884090110200170fc094da8312646f01149b5ae098e,
0xb60ac648d629948d561378d4e134a5e63104c6e106c12d8b4867a3fad838df66238e02626b6066e36497504856d7dc60e0f4b35fa0916cd62f4442124045b859a967e5a296965a8c385468e1662896aece3e9282fc12a9706c43d0d729ccf5cf5394a8e82dcc24505c98c04b118871b4910e8510643710c5e18861199476b0f53602010140209d050cd343f8b9340a438cc520c170541302c210a07c37cdc04807c110200170fc094daa2e063180b,
0x1089309433543d1982e0a9e88423a4ec0e29f74068388,
0x13d9c84b02ac2a90a9c0b90af40af0acc6116e6920dc4,
0x82ae341b157dc02a60fd9325620d43,
0x82a233eb157dc02b210093255e0e43,
0x4f67212c2a90a9d39f6c45b0f6c36fab9a8648d4f4b639ac9478300490036b16e8bf9e2217ea44facb85887c63dc366824e442cc6a3cefa61009bd265592399af5270454586c98f1d95cf78987267c1c2a89971e10b553bc8c4384a2a0321b8020f00a7f2343f8d8468dc4b851394850542b6bee32962d884e88927ab201d0a20806c8196023472eaf0f20b0146c2ca411c446d4cd57282866681c6629060b82a0000e310040886d4188423a41000b9bc3ee038a,
0x910af1780d62e34b10f8c7bb412720d4457860207e45735ea2a1e6eb7cbb19618a2ac43cbf1c10229c454f0b7174b0d98762e260618844a5f958d89c0d97578790d816028d8594823888da4621c0001c190dc01078023f8d0266a7f1b08d215b5f7194b16c42744493d5902e4e3314830e8511883305d05054110da831084748200173787dc9,
0x38d1c9e021de4428440800c41f17c08ed407,
0x748d68487fb2dc6a0c08c08481321c66c046662a684182e0a82204003477ce91bd0786d48,
0xb57a915a44a67bbfd2d5b80d0cd3420c17044080108b718a3a0d44611bd36871cb,
0xa38bab998d5e984d5f810d8db632d5b924999b58af1110030541102011e07c4740d0422dc77ce918a6a2308d,
0xa58ac56994e95eccd4c199fab25126f320e7d6008c4fc382206d0210800fc6286917e2dc30c9,
0x4de4d5d339649db1f225c891222c2db221f50f40201b40842003f4296a26286917e2f005cc,
0x2d8fb24ec7ea6ae721bd8d2513e06ac441999ad9085be17685ca0823866185a87a0350440806d0210803890a5a898c1a45f0b,
0x52c562b4ca74af666a60da16e45f2fc4,
0x5fe8a01a9e8082e0d2014c6e1a46537a74a2004487a1008,
0x522b33de5adc8520852f8c50801a83446,
0x94d653cbb453fe74542d54545b28651686d204c00104088fb02573a2b09,
0x278378cefa03ee03acf701f0889f00e2a506206959049144050b,
0x2cfb8b51c300cc268acd180b1d86c5f0c49c365a1d3656d3d910030609fb95cd77985ac1425252c8b0284a6420b0d840eb094540643707c01151efa3d06d2452a438ce31043179393b0062b0701140001c5d14c280841302c6abc647d230884b40d0541720d345b83c6399c26c4f1b445e07c680444f871c0e0da187000eb3be294860f,
0x14f476a171e383687d9ce9321189cc6,
0x34427a25e0c966d0fb39d264a7c5,
0x59a69a4866cce123687d9ce8a25644481e2844e8038a,
0x6a6593cbe6cb472188f00d9bc301c4219b33848047fd9702831cce1362781c1d8e6028da1f673a2895901f0884f01884903803cc,
0x8384f0ec9b1cd9c33db8e0141b302a5c3a0c22c9e784b809c17c3933be7837860008ffb2e0502a5da01f104088491b43ece764a2a55089ea548a208803cf,
0x33c408d26921a46347a6d0fb39d5ce0c05,
0x4660b8a5b0a8a55098a4d031e66bf4a3d6b17606067bc3a81029008690c848b84bb42b450f12d7a26004af2605a129c4668cd27168d51451284020f01e013c87e8aef291ca2967bc742e2cb5b800700580f8223687d9ce80e0620501e27002433c83a2e7f2209ef04886609d4,
0x45c316ec5b5081c2054e04cc2,
0xb002d0a1e940c5d35130a319c9d4cc0180241a00c14048410ac940040f0ab6fd094d803145c121191070821147,
0x163dd6f117923f68cce4615c0f9b43ece74cd0c20900f02017733009cc,
0x15bc58f769bd01161056f40b4569157db43391857156c70129b003e6d0fb39d3348b82403c07c100230582ee660e,
0x9bcc83ae03800bc7d6c9f3231456cc7e9e44b32eae9d0d48e08066368a610980408c921244c09c3305c1501f3341201e0403687d9cea2e38c748230581a00ecf,
0x28168abec234663401f334121170460b06047,
0xae2a351f420230954ab4810bc6682403c3a40e8bf87c3005bc9,
0xd6cc2bdb0207603510ce96bade3913696810bcda49fc5b108040203e35fada3a75a090683300c1405c5c28484109c154f42b2501345093da4f25c8a7b2cf78e8577961a5ad9716598c00250e0d80ab6010780b03c07c18848078100da1f673a8b89,
0x5e202fc867e291796e188d4c4,
0x5381d81daef1a313a872291c03c022189bc2b0361a6d83d1a850a43f46418096128a8218bc8dbc20582b8241b43ece75692b456c119f427a0809f0120984085002c05241c5516,
0x14804c8408d2611035240b2c2c58c1028ca120bb4be08c1ca1a04089c770a,
0x4a47768a559c0a5b9b8a615c0a67283fc5d17c2c0fb20e368e75febf403a2888,
0x6aa563d945574b4400fb027368e74a62a5278050110481222b0c,
0x11006a48fcfc95bc7226d2c264b5502400c5e1635adf1f0eed6bf4340a0824a24a4385a6724952820082b110db59f23082225d5c0145eba330a425bd64fcd8a2d470ea259ea6049a312f9900187263845c3a068189002e074288020f016079b3b18096a20b5b2bbe005f0b03ec6d1ce8ae04e4f82402212222c6120e38c0bce,
0x4463604c469afd6d34fb1b473a100240311a007c1d11c08c8b8c,
0x2c1ea16e92e8d6a787a5e722494dad8241a00c14048411242b251040105633bef9184113815d198522c9f9b2387554cd1897c3924e2862891652594aa52d94c2533951afa3d12a36b26d349ffe3881188c480170eb148b384dcb81400103cd9d8c04b510be091ee61607d8da39d15c2881393e09008848aa51164d0610d041c7191,
0x13808aba8ba43541a6d75a09c26e5c0a00000e059b3b18096a20fb1b473a2b85102727c1201109154a22c9a0c21a08390,
0x1702d6593d52a990e1696c920227c978be640f81c8506984420304c098460a8d80b91a19b9238b5aef8c62b34830927d08b96330a47811c3a9784bc4f21b02cfb0146d7c10d041c111043c483710a008c462400b8bc8c2d0ca5c00816011b3b18096a20fb1b473a2b85102727c1201109154a0963a08b2683810,
0x50e1549a5bb589270008593e7ca9a5e2f9903e072141a611080c130261182a3602e46866e48e2d6bbe318acd20c249f422e58cc291e0470ea5e12f13c86c0b01401016009b3b18096a2048308c462400b8da2f230b432971823ec6d1ce8270903405713e0442449920f41a22ce,
0x6d65499049d472696da610304c098460a8d80b91a199a43d6910d2b34830897508b96330a425bde028b51c3a89675e12f13c86c0b01401002120c23140182219b33d793d170164f009db632e0623ec6d1ce8270903405713e0442449920f41aa40f01c60740c52,
0x33c408c22921a46347a7d8da39d0800c05,
0x492021b659f25e3e050108260a82e19b5ad20c2e58cc7811c5e12f1563cf21b005d0b1b63053ec120c16011b6740182710a00e9b57219b33188b80954fb1b473a09c240d015c4f81109126483cc]
private def records27 : List Nat := [
0x253394c254694b6fa14aaf414972a008e740e4c8147bb03cdde26f2514948ebe16104c0a0910300684e20e0fcf789,
0xb4a239340d18ce0003b49ffb6d69789b4d278c4db3a005c1f6368e74240ae27c08848c740300684d09c41c1f8f,
0x253394c254694b6fa14aaf414972a008e744130300684e0807e42647,
0x4a672984a8d296df42955e8292e5468d45c6d44695a09b61601b2921ab50489a0d0060a024208564a10e154ad67005dd289d64fcdaa62f9901c9b6f821f2ffa441b9e4a180702914966d7e70a20da693c02078046d9d00da18209bc269098c25b08c7fc7126efd9702803a6d5c866ccc622e02555f0b06da4fb1b473a09c240d015c4f81109126422cc,
0x182125d7c983d3c3ffe9124aef9b4de48626d9d002e0fb1b473a1209f0222681608401f01c0f0c,
0xb5482099c01ddb7408c2d4946c36491aa35411f6368e74240d028052c230582100f4b,
0x1ff1b6d0e803f5d0ea6d5db716da4a43c0226f0ac1883e6d9d002e0255608866cccfb1b473a09c2413e1a08104e02226403cc,
0x85893e828522e8755389948ac121100324ba090d37df36e6dbb84de1904d2616cb979724131c10c16d012abe434a8c1097fddd48951494da68c412d84629388048a283cd1a808022a18a1f36ce8017007cfb1b473a09c2413e0440f09,
0x131822388a469946c3a83a0b13292801407086711741e1b33609a7b8482311883e029a35011b67400b81582403e7d8da39d04e1209f03d224ac8a,
0x25b1087f010d2ea4026433de93d8e81308058696b65c596622744d00266638494dbd8ac121101e02c2d3654124e201098231b08d228a0f36ce8017007cfb1b473a09c2413e07a4489,
0x85836028d31ae8118808db3a005c10cd999f6368e741384827c0f42207c26406cb,
0x27d230b8a9fa7911f92810bc3305c151fc5b1087d8da39d3007482118a3785fc9,
0x161ed8f7589b81392d06135b27a28c859927b4e9281a8823b02610028030540d2601d1042c34b5b2e2cb316aa0012b801c1b0ba055b9292f3048066df44c70846168d86c91aa09b79231a3d1881649c40268cc3c45141e6d9d002e00f9f6368e741384827c0888,
0x9c8c7bb1fa1002218c2fc5bc5,
0x21b24facf68d81005855a54c769281200fa0327e8609,
0x587b6e15621f1b81f9b665993a1a84e03e100fb1d2378e74da044184630a,
0x10c756f123448d33ece74da0c231cddc6,
0xb6b69d6a10091341a00c14048410ac940040f0ab6253600c4fb1b473a0e91701f0801149,
0x2c7080d3c02502205b0f0abe47e91b67e6b0ae46347a2a11e3ec6d1ce8c245cde1bd25e330120b,
0x772bb8465404c209ac50a030268ae421b8f101b89361b27400d1a321abf4fd5b8d0083c0784e2cc4b0d1d0b8b802e8b72684182e0a8189f6368e74e903a1848b9bc37a03e100c,
0x44c119333361ab74688845c448210441a00f46,
0x94875044d10fd0312005c4e8194b81109f4743fa8385,
0x129fca792a17462a2db2b328fb1b473b026000820442b08,
0x4f648359df389c0318ac593db95188b8608866ccc02776b5e4f44fb1b473a08c5104426407c18a0e1144f8c,
0x4ea4614442919008963b3199a389986d12e4054dc300366e675e6cc53d1768015bcbe87b13110ca5c9d182c73384d89e0700a190fb1b473a08c5104426407c18a0e51e228c,
0x1640a3d1cb603c3bcab0a27da9411eb9a796b5cea110a40891d04c10841c50045bef576808a,
0x5a8bc60bee22a6283f365046ba42dd0156d0e2318ac089b9d428d2bcbe87b13110ca5c9d1e64de4a459c26e5c0a0ff2098442691d05120e13050045bf7210b14c,
0x941fb57115663078351639148b384dcb814104c5120e13022dfb80e0f825c9,
0x1593dc0a9ad62f9906e84622e0364055b4369a4f3ec6d1cec7614483a3e89828022d40bf701c1f0e,
0x1289fbccdb60a98a3d2f990110ea29045bef4042584,
0x4fc5b1b41090115190310828b86,
0x5ba76d364a695c4b512ed081909a07028278825e928ed21a8919af21984b8dc759a09c26e5c0a00000e218bc0780a6cec6025a8843207c5108b01c050062724607d90a1b473a4e0e,
0x64a424d02d1bac55f6e0d081901226834070060a09e090825e8564a1497400b8110ea29022122c48f730b00081e029b3b03e83a442e79527f44913a3ec6d1cea5e2024f8e,
0x325205a814824030481a2d0141cdc81043b032e8558382d08c4f1f88626cb62d59c0abee8044f8e219e3f045a1b37566c364801a3541725df37520503c013676a40c04b064370887b47027f8417b5558780e4dd2844f326f2522ce1377f86d24544008ffb2e050043a28be6c25789422538916247b985821903e8385108b01c7f4491f6368e74b,
0x2dd28e4f336de9bc948b387ed372e0507f8ba2f8581b49151083845a021222885,
0x948a52ace052dcdc530ae0533941fe2e8be16083845bf47fa2885,
0x4c8c09b016c8db174895625a85e433e611b66dc96698aee4e9285406a208400a0540d03c0782a13826058101000c4ef81f8c0710649bd2ee11ca,
0x1064f1c3f6c36168b83f1005b36e177736702a6b58be640723d9b2cd282c60be14057886d0a0f880be77b13110c86ea210708b910110a200e0f8a05f3898028040c,
0x13f348e123f48d187810781143b235e789f01a978f8140422310e3bc660240dc05871c6,
0x770c71a770d8fff4055b4bc98242ec95d2e100db9c0b59901c8f0b20473ab05dd254446bda9411253445b6ed59cf11e7384d9ec4c44ac117ce231822fa0321b94854bb45e8862f1d6bc13796dbff65c0a05f0b0ff03a2d2020f9742914da48a8841c0c4459c6406e740e148046050a,
0x941fc46d58c5599a1e07b0e45f270ddcb6dffb5e0b826f2507f81d169012e8be1601f1b491148a561c463045f42f4190dd442908381888b38c80dce81c29008c9,
0x39d68d551fe701328651681d3762546be8f4153652687d7818c39a29d8c1fffc4368507c41b5558781ec6d244190dd4420e1162089f80e0f82407,
0x94f2537e8c53ff559d150bba554545b2865168547be8f44a8741b49151022c410990442b05,
0x4047fd8a4b5c1bb1280a8d7d1e8950e836922a210708b1322884,
0x301377e5a074de087cc0aba0c21d08384588273a2645,
0x1168fc4d056ceeb0263258269dd30b494d7a2781c1d992e990b30d8dc6c92ea0998320a6f66927929e62474a06d18a7f86b3a2a150dfaa8a8b80994328b40e9bb12a34a8fdfa767d250028020f97e292f707a1ae60554e122e547416e6100808bb2210c6b20b638894f3f9bbd12f574123dcc2c060258da48874288321ba88188443da2a8e36aab0f01c9bc329850108be4e10708b090778e339d02a0388,
0xb78de29e03917c9c3786530a02120e116120ef1c673a0547,
0x10d8b8371004b9b534a8cb0d2d6d6f18000c10b2273a120ef1b43ec5fc391982dc09cbb1408ca308e,
0x13d9baf6ea4c06e6c368704ff8e1b95671413292d8262112b29561221832520a45928bc1b99251c1100783a0f8b480814010205e89e0700a1904412bc4a711f44a173a08c18aa004a6d0fb3f702e808fe82728030ce,
0x8e85c5b793003796dc37c7c0a02139d09077811831540094fb3f702e808fe97f0e4660b70272ec5013,
0xb4eec16e0ccee380a008102f59c26c4f038050c8b739d0460c4171b43ec5047,
0x252a948e525bb4245b78e1108f2247b985839d090778da1f638c7f50020e7ee80cb,
0x12914a556d55ce9b43ec289073fd7eefd08,
0xb792380e9251450933cd20bd8f618e51dc6839d090778da1f62fe500b719804e4ccb,
0xb38c4438dcdb75ade1e03932051e808ef31496526b7a7b0778012944ede6888de89efa546be8f44e52a1b4d27cf92f18c71197290ee887cb9962239a3866184811858b18644920596810bd8f618e5348771a023590cd99b7aadc37c7c0a02102802040bd13c0e014327ecb81401d07c5a404e74241de04a7d8bf9402dc660138230620b8d,
0x51a1ad1ba564156444480669a6660ec79a380a13790000bf269a029140e030e486495103612af6b74464b9afd1110c370c0018225a836638452171ad76e55bd75f17a2c09e1e3fc0501c0e8040281e0083e030da693cc6388cb94877443e5ccb10411c330c2408c2c58c3224902cb4085ec7b0c729a43b8d0609bd56e1be3e05010864080b4809ce8483bc094fb17f2805b8cc0270460c4c,
0x3253073514e430310db3b677e70caae74da1f654a0c05,
0x1429a793c3e449292f16bf412110060898e117058030a61404273a120ef1b43ec5001d1fd07c1fa3a11e0440bce,
0x34634f335214671e1e180252204828009c112b20824707,
0x44ff02ffc8030c50f36069d119a794515271b7a2ec5146ca3d6ca888019bdf4a292a18823b18e0a11e2684a922342a12af64950216b650c34b8dc0d8b8431005a80c0ead0c7231a3d4092417b1ec31ca3b8d09124a6e1be3e050109ce8483bc094fb17f2806601387e23c3981125e45e1050,
0x24d05124104087a50083b4eed6c829b825c16346a6e24fa1106c220c4978b7c20614c1d5b70df1f028084920bd8f618e51dc685e46168652e39d090778129f62fe500cc0273fa1fa3a11e1cc8681125e9488bd3,
0x11d0b8b6f26001c1be35b9846f75bd90101e009bdb219826ccdbd5470cc040c23190233882c532e42cb8c121d4910217b1e32c70c72b443e5da43b8d0c89b86f8f81404273a120ef0253ec5fca016e33009ca,
0x325424d7eb040337ba0631c2e74241de3687d8a002f07c0e8fe87e044478d,
0xd45250c0c1cb6ced9df9ce74da1f605e0c05]
private def records28 : List Nat := [
0x2ed36d6dd79ed123350d331da470eb017ec92b0af5b5b1d8369e0619b02325c861b8602d41b35aedca90dfe2f4c136661d13c3c4245a0280e495010403235fadf380c020140f0041f37d28e088660446118c8119c41629972165c6090ea4881008a2f31c29ce8a42e1d0344b5195706a39a8669e9a6e6989a56690b7cba21f2ed21dc6801820194c6d349e6589a3a7d1a9b91370df1f028084e74241de04a7d8bf9402dc6609,
0x149f4360b044188144ca5ad7bc8c2d4352a63a044280120111540801f8a,
0x13edcfff4b86261bdb4372083890b7699cc62b022290ea6fb5f269e50a34826f3c3c3e0580a010321b910913feda2f2608581701209a4ae0c006638402098c25b1f825584a4a1c1ce9f60626d06184405e0888,
0x85041068a84c13146d3f324a2515088024570603986191c4800745,
0x472640f6b5920d549daed1bbb759bf11635003145dc0e09259f510c118d8468622f84fff6d0e22f9cc62b022078862f2f23a05c068520198e100824b091423d1f82370e8b48083e7b0c5f4c4414081bef0127460a12928700c86e441ce9f60626d06184405e80c8,
0x2ed36d6dd79ed12435da3acdf8a8ccd6eccc09ff1c017e0618d226c0d2e34c88c34fa18d3cad4d6b9d422148df9ff81d0f05a0280e404100c8df780c022b1c23f0a4740b01f0040f014021b4d2790c5e22122305094943839d3ec0c4da0c30880bc7,
0x5ba90d84ff2e36a6cc5006f2ac6b5cf03d8ea6ebc442904af129c48b123dcc2c04a1609ce9f63681110c94041c2880f932116808c,
0xde4c13746ce7bd8a9270988f68430645f290eb178373743385106d349e0a040024dcb81401d1690107c561c46339d3ec0c4da044046501fb8983f822cb,
0xd9cce7c789b13c0e0c80503108808c071fa0284cc7,
0x9b89706c7dbb732c137f69c17c391ec906bb4dfc9c4631580a04002008ffb2e0500745a4041f39d3ec0c4da04494808ca03f703e7f0b,
0x59c6221c219b9b6ccc14080040e8b48083e73a7d8189b4088a801181f1144c8a,
0x31c3314d25d361334ea4d83,
0x2a4bd48801701b1b8e00b3512435da10c19290eb1783759ccf37fe7b36d6ed004e6d349e0a040020f1fe4789b13c0e0c8057ecb81401d1690107ce74fb0313681115002328007c0a07e01c228d,
0x86c5c37531c548fd28237f4940129ed09375add7b7eee01808ffb2e0500745a4041f095e2538942221d452044245891ee61600a0400239d3ec0c4da04454008ca001f3fa038b,
0xbb4db5b75e78378e029d4221481137fa245fec525ae0247b7a6507f8e6074580f05a0280e1efade7c04100c81f014022dd39151afa3d12a1b4d27b9d3ec0c4da04405c08c7,
0xfecb836d6507f8ba4137bc245070140fc2887,
0x2e57e87737166811c2203722dc49249128e0c67c943408cf709040e102b0480372a5c0781509ce74fb0313681123008a03e7f5073783a44f8d,
0x90c995978ac7b3d8527a2c934ea3b0384f26d9c6381b3816130842814cdcb91ae537a18a02282c053fc547be8f44a8e0380ba601941d38127514822044245891ee6160561e0de3b46d349e1f39d3ec0c4da04405c2280f80f41c274b,
0x1679b332f1ce9f6368a7c4,
0x21800c573726dc1a28a9ec91ae8027ea577961ae05970c6786d250d0233db2bb09040e1028040f014ff180275b93420c17054130842814c97bb2039008ee0682c31d8c82322b38c410ce07ce465074e049d452088110916247b985815878378ed1b4d2787ce03b9d3ec0c4da04405c2280f80f41c4ccb,
0x4763981c18d49e18bd36189738433f1c0d9b95563d820955c1118ec6413283a7024ea110a408848b123dcc2c03e028da693dc0719159c62086703e720175da2b0c03c1bc73a7d8189b40880b84501f01e838a,
0x4ea4bdc44291900887268d50c529bdb973283e011ce9f60626d2048227bc07cfe8911042b0c,
0x18f2ce4d93d127b5e7581c677c76700e6593db832e036433c86703c0274e0be1c8047fd970281ce9f62ac6d02202211407c9c89114409cc,
0x2311c0c315a166319b322cae86c5c27aae033beeb277262698a2bf29c190dcd9fb3cb72705f0e4023fecb81405595284405c0880f9391222085149629c4ccd,
0x2d9c8642efebc616cb89e8b04e0c84b2618b82e1d382a360580a382678378601581f0140210ce07951efa3d12a1b4d27b80e013bb4e74fb0313681101708a03e03c9,
0x50ade888424a1503c8666f04,
0x525f2e04420322dc520907784,
0x1260466b150c0416a021abf7075b93dcadcbdb4ee18ef3df8aef941ea801aec80701d0605c9ee928a225ace8499e13a0a19a684182e0a856091d0638406008302baee540820a01e269088f1362781c029bdb219c0f1d8e6092749ce9f63684cc6,
0xb0628d180c01b04c06c2d08c5c1f886200b62d40500c0137b643381e1815c1242139d3ec6d0840d02801049,
0x94ded1ab72fcb075a40d8d9aeb416181f60281b35ae3123880e998c0184287811e43304209ff1c288aa099b006688c06ba1824187c02380eded90ce07951efa3d12a1b4d27ee1b1183a61198533b2fca70652e2dcc708ac124e8eb3dd250e0201ce9f63684480d47438c340a00400380f061a358623351,
0x46c6e5c2c29bc140e99c56e54626cdcac0d98834055806d05a3f99f72dabe2113d96c9ef4e0bd47097a28b83e011c072a3df47a254369a4fbc8beb7b0c0f089c21f6824a1c2000000e51bd6128a88d0887a8c8c80742890276afdc23c73384d89edcaee540820a01e26908065f905a2dcdc3623074c2330a6765f94e0ca5c5b98e11e01c0287639a74609c219a1068297215824018026f6c86703c302b84e1982e0a8249d273a7d8da01c0780e88,
0x3c17a97a21898d88c49130e1397073d4503a144813c00d5fbfd6e4d08338478e6709b13db95dca81041403c4d2100cbee1b1183a61198533b2fca70652e2dcc708f00e0143b1cc2b0cc170553a304e10f20b404803004ded90ce078605709cb90493a4e74fb1b40380f07,
0x64a69edb9315824084e74fb1b42240680f8d02800f4a,
0x33f400e14b57ee15b8478e6e40cbdb9b86c460e9846614cecbf29c194b93a304e10e71315ddc826ca82dc2b2d04f0f04131c2120381400c0503c0137b643381e3b1cc4d2101815c270cd3420c17054124e939d3ec6d05,
0x78ca5abe2d9c1d210da83c8666f04,
0xa076222b15622a89ee4a0815e05c8152c52df573128a27db4e627c9286e74fb0c245eacc5,
0x471b6b8f99e8024ae7564b104,
0x41c2780a4d9815ce1d06131c1f8aab9d03e5044,
0x50a69e5c334fde44d29ac5008302b82484273a7d97384407c1041d1401840c4c,
0x169e50a16244e80bad29ae229af11c6ddc70dc60258000382484273a7d81604407c1041d4cc280308c,
0x2789a71d00ca25d17cd73104524ae38d8caaee0c04b0000710c5e02c5789e95a2724ec0c07,
0x5a79065d0ae429c5a07809088070060280270ed9a66238eb80bf70e4c00d9c35030f56360981774ccdae846d60b84311ca39005a8cc4cd41030808b7076398302ba687b860259c2f7ab20829727198a41874288c4138660b82a70b4249d273a7d81e0d008807c8,
0x8dbe779face1da8ccd6eccc09ff1c75c05fb872061eac601b04c0bba666d741b08dac1708623947200b519899a820610103f034ff4513d17065ab96a25a5f0c5a2e9c59fdec59ab87ae178202f501f79009d050ccf7468b9094540e85118807a81da072b8ce16b148305c150493a4e74fb03c1a01107,
0x40c302fcd8d2846913ae431a7960e56ac080870bd0a321ea1f81a163a02e44ba6ba2822bce1c6cb957701e0a0824a1c3f26908180960000e1d0a2311c2d092749ce9f60783406,
0xdedb969d7770ca80ac779904126fc1400d2803c0135cc0aba0c20a44d2101815c125ceac65ce3445,
0x1145f82e034a169a7b065dc356ca8215b905a0242aae74fb03d1944480d22f47a07ca,
0x2d6bb3fa3f704cecba028ba3cd770085db1d280b5d650dbf215e7eda19b491de7f6655c36b59469da46297b090f6f388ad5100553727c8208d30acb47ac3c048440381400c0503c010ec73134840605709c3309071a340a409454000070643736541099ea2d48608c6c234e20b8863012c623dce3385ac520c17054124e939d3ec0c45,
0x4f7b67f46242ef820dbacba0517200aa1f81a1719d9400efc2e91e22bce3185dc711d6af510c118dc3612e469c41710c00128607b80e2a096718c470b58a4182e0a8249d273a7d84,
0x10230242d58c138ad4318ac7082216af0348c8548aa0685c3a0582a6fa02e44651bf0ba7a1ae8a188228a9f1c6cb951955dc18096369220000e1d0a2218bc270a411c446d3ee404200174720c06,
0x5335021726c55c613a0a1998a4182e0a8e91f708005c1884438c6d48,
0x85ca16fac416d8bcc58a48586a54d939546434d90340b909d050cc170540001c3a144748160401848bc0b81a088601d11b437a070d,
0x1aa92fb6506c328b40802c0e814280b05c1cc9baa89c29e36922270fb81715c8684c07c1160748,
0xa5455124d3389ed038a2c5eb89a71325298498ce10442d0342e1d0340b0270cc170540001c4e14823888da1f008e258a36748fb9010800506122f02e4c82b01a0880bcd,
0x2d8eb62ec7bac42f31aba21c8c83915ed1d8d5f908079b8182a3b0b0d8d81602898219aa5fa112984a547dd9557b34da7600d03dcfe09c3305c151f48c000071382614823888da1e0082b04803004e258a36b5218491fc5b108474e938d3ee404670c245e05c0d3c75a2dd5659b63780711,
0x58bd9c1a7b9b86015c153d28056090fb83d2803091c932224069479b403a288c,
0x1bdb4e69efba1582407a5008901a596ac86,
0x532162b4ad33d5fd0d406122f3690a44,
0x8d816377e0a40458168e638a21d5507f38af4f16ce2a908912f88c5e87261509c1f008ff2b0701145d000076fd2835ce80c04b438ce3113910c5e1399643d024f0e298ac121117f5485c0c41b1b89738b203004e258a36b5218d9504474e938d3ee0f4671401848bc0b81a5966d0d,
0xf504c7db8d0389ae338ba4caf0c4cd9de64d0efd754a07035c453a05d38a62b0f0121100e00c05004e25dfc28d8ec730605709c333153420c1705446347a3012c0001c4e3892d9504b5218315485c06c6e25c124e939d07a338a00c245e05c9,
0x9fd20cbdbd8a468f70adc82d0122e7202b008901a48e0707,
0x1589b175b9d0f999364a29664e86a100541316a4303c158247198a4182e0a8e94fb19c309178314964480e87c48811cc,
0x558760e0586c8a4c0ba68d45c3fc447311e4aa68dd091718c53d411aae005a065cfa460000389c133905a0240806caf0f20b0142c1ccaa29e010e91f72023380a0c245e7f91c0314964480e9c60f807d0,
0x18a27a7f8b83170b573fc4b5111ccb4b11e4aa2d15a374244b3f718cb35b79c653fabc2d8f21b03c1210200b1b27050c82c13f52cc5ccf12a871a9e71872815b2a1e0242201c01a920100a00a86f398e47a08400df2145ef4ae8469717c76398302b84e82866629060b82a3e91818096128a80000e1d0a2271c496ca821316a430620d8dc4b8249d273a0f4671401848bc8,
0x4066adc02e03ce6a91e4110033d36e823a1093183d07c8b86]
private def records29 : List Nat := [
0x67e718662ca15015b2a1e082090880702801a920281e00a86f398e47a08400df2145ebae09c67188361d8e626908180966ca823712ef516a431c691304a2a09c71244e0c0ae092749ce83d19c5006,
0x2598f8859fcfce3168af71697a74c45a8f0ca80ac5ab9de6410485c1efc1400d3d4a00f0051435cc0adec59abfce8308e1a8fce35b8d2260ec73134840605709d050ccc520c170543012c251503a1444e3892124e939d07a3385,
0x7c4f70b31c50b3f2cd6de2d167edc8b4b98aeeca0b5154056ca8b5720824222922e0c2801a869e81e0098e71a2860551e7b9fe74184710c52269080c0ae13a0a1998a4182e0a8602584a2a0742889c7124249d273a3444,
0xd14b36c89d4c83535e6200182a212255129e955907d2300001c4e078e33148305c150400a160e65514f008748fba2f0740c40e9da0fce889,
0x45e4a250250b49bd586fde20156ad294d5896133346c0b0fb8c84306001f07e028f1cc63509a6058c,
0x447111b4a471ccde4d5d0f999364a29664e86a1009c1151a3708bb24c25c718a8503fa91c948cc1004513040c20fec5330203f316341a170687fa289e8b832d5cb512d2cb452cfcb35b7a0a198980f292a198e4784a2a03ed0806caf0f20b0142c1ccaa29e01052b149451d6c9dc1d7a91a360aef3213f513856090b0d2cc7c47198a4182e0a8742889c3a47dc890c245e32018a5e03a078a,
0x1379c734d5d0f999364a29664e86a10046d27045411c5a37110a414f42216345c1a06615824a4a866391e128a82704e7198a4182e0a8201b2bc3c82c3a47dc890c245e320cd25e03a8601f07e3fa0bce,
0x2817602f5b0944d6c6f6ac877a6ae667bc4da7cc9b27cd456ccb3274350802a0cc05e9301e23866184045b934383af527ea272346c15dfe238cc520c17054748220c245e3201881d03e11c9,
0xa60d1aac36113b0d1bb8f2ac1c045174e3ba612e38a38660802081841fd8101f9db8e3ad78790d810058e0e828f51609fa95dee67881f6d50e353c273153420c170540001c4e0ac121308d1b01e008748fb9121848bc640314bc0749,
0x22f2512816add8199eda7cc83111783c3681f8c04d36b25b89,
0x318205d20bde92e02e3edb06f56cc83915ed1d8d5f908079b8a8ec2c36360580a260866b46a1121468e2ac660206175c0434f2e0eb57e577f88270cc7d2300001c4e017a4c2346c078025b93420c17054749c69f7088309178c8062da1d84d657607e19bad280420febc76ea6d15,
0x3e9369fd2761182042f25136c1bd5b320e457b476357e4201e6e2a3b0b0d8d9ab058666828986b0866b46bd723947044d3c998854a66a61010e17b8ff962b10f1c0984c08452540cbb86b6e4f05d100553d56f0b1a8534d90629eb53980340b9468f73f8e3de51955254331c8f09d050cd3420c1705446347a7d2303012c251500001c3a1444e1102b720b404805e9308d1b01e0083c038051553a4e74fb912184369178c8062978b,
0x2112152984b506957d840155ad34da4340240b8c270ccc520c170540001c4e1308d1b1cb1d23ee1106401a4086d47,
0x1379c734d5de299364a29664e86a10054424558080e068014229a66b1efc20046d558471428c4429022470c633045f040c2116c0813fdc1ddd9ea6afd3f52bbfc4720d460685c1a058b611c811e01c0100a0f04e1982e0a8000389c15824468d82aa749ce9f72243086d22f1900c4a,
0xf88577b85ee0e810082ac8518449849fe2953d4401540d0b85c8df85d45045172aee390a8d1b04c000070e851138554e939d3ee448610da45e3209,
0x4c86c9d3f52c34b310a84e3a51942204037b0a06,
0x13bcf7ee1a50d39ae6056f674184b701a0213355c9ee71bc4722492032c0c55a9c6d43046721c7639a0a1998a9a1060b82a180961d0a2271c4902f410103ec0f5039c0ed71bc560904e092749ce9121848bc6,
0x9de7bf70d2869cd7302b7b3a0c25b80d049394e757384458c71c7,
0x11190c2616a6b15335040087235c2f7ab205c9ee718302ba0a1998a9a1060b82a180961d0a2271c490725b9315824139c6f092749ce91245c6d46,
0x14d37ecb235a4c24acd2022e58401f70880f1032030348108,
0xb766063b0b0d8d81602898219ad1ab9237b69dc31de63c6fc0e2b128008051c0d7302a453fce83085d0ec730c04b000070902f73405208e2236de8900991902e5050e851138270cc17054b52182338dee248493a4e742203c37a710649770380b8b,
0x2da24431001422d8387108be3c18c563922110b8e4994823888db7a240264640b909023b1cc274143305c15094540e85106437138e24ad48608ce378493a4e74222380786f4e20c92ee070b,
0x2872871e5dfb166d67a772365cc161866e19828f62140201480a8d42910f7c34db69c90d2b100417d708b67108be631586218c04b0945406437138572ea0583995453c125cdb993ee8e01e1b40a50a41903603a7f0d,
0x21021220a358602250fab199a4008daab08e2851948274143305c1500007138748fb8441846d0e303e0761f82042941e808d,
0xb766065bcec628b0de50366549805949271e0a50cac008c71c0c0aa3c453fce83085d0b8113932e4b960e65514f392a99095a67abfa1a83912b5218c008c2d2484c238999b58a660206107861815c3305c15128a4a189454000070e851138e249100e4fb9743572dc98ac1209ce37b91ee458493a4e74890c237a7107,
0xd259550d9431d8a23d6f3096e034274d08305c151102b0487493191248471c5,
0x408726dc9df71c8b128a8271c49092749ce9121846f46,
0x150b5abd40971517be6d99665b9d3a1a840151d826f4e94fb1846d06417f3341f214bc703ef10c,
0x11124ac52efd8b56b3d929b3844120422d21309d692ae5bec2a9e04c57de4c178586cf21b02c138660b82a114488158242b97503a4e6dcc9f72246d0e303a0630a40d0540800c8a103678a8612,
0x5c1daf9ea3d6720718572122e9e123ea8730b0051ca37286dec5328caa92a1958638e04788a610ba13a0a1982e0a8fa4606025800038742888872744a2a09c032c0c502f43c0113212b4cf57d43d04094fe2d839d21056090923a4e6dcc9f72243092103c3686f01897f2020682a0402840b92,
0x2872871e5dfb166d67dcc572ea0e6dcc9f73690a419036264acc9,
0x5abd5b9d8fd1a84043bc54ad9091b60aaec12ae290893d64441abd929729c20050b0732a8b3a9e3e9180000e27088158240f0044c84ad33d5f50f40e939b7327dc890c20786d01d0312fe1f21481a0a8100a12042e80754,
0x35f1eb2e0eda8f51a590538b93dce54a042f0b834394b1e2d89b1f8e113c3c204a2d0387f300050f85b073a7cea7267ee90849393ee47b726d5cfb8e458ec730605709d050cc170544a292863012c0001c3a1444e3892e379102b048124e939d2243085,
0x59c326f580586c5a1b01970802c4c0487cb0b8305138f5634887a7a010e0d6a048a181522bec9e1fe741842e90cd1704e1982e0a88c68f400038742889c15b905a1fc1205726830023a749ce9f71a84401e04003806883c346b8814e,
0xa1467f8b922e56aac961908d9391077a2826cfbcd08309454090264640b94143a14408081f607a81ca0768ac55100d30cc17054273400001c4e11d3a4e74fb8d00ac4406183c080070e301a074044f,
0x8bc812c4ba7b476d918d42026aa2a3b0b0dab0361c0161140a1748668b898044a5f94802078238b8962368a3608300065de8040a1e062a7b2e0ef9005dd7c27fb95e984a5517118d1e8e0fe357ef5640b94143a144a37ac08081f607a81ca0768ac251511a154d30cc17054273400001c4e11d3a4e74fb8d00ac4406183c080070e301a3680e8f,
0x1e0bd4bd10c6c9c4624898323208284e1982e0a8e94651a0110618408800ec8,
0x40870bf02078100e343387a6d46,
0xdd87f6db4af488852044984a54bb1542e18bb7e174a7114630bb8050383c3962e5ab966643d590391ab93dc3b1cc1815c27414334d08305c15141a4ff88a250288a63012c0001c3a144190dc4e3892e379102b048e558493a4e748903c0800707,
0x1bb0fedb695e9110a428349ff1144a05114cfb84090a8084,
0x1881b4116cbe138845f2f9cc62b02272e5ec5d85c3174ba5388a3185dc078282095098a7e72dc9a42000038321b89c7125cab092749ce9120781006,
0x67e68262699501e082070280281e31854e3ffcaa6d12a389309318ac1d8e626908138660b82a0000e0c86e270249d23ee30c9f83a8ec7f08,
0x2784974cd114e1dbb80001c0b140ab44e49d00a2bc4f40c09,
0x410021567074807a9a6c81c8d681727ba7e989501e082070280281e72fc5ddae846d428c4713a844290763989a4204e828669a1060b82a180960000e1d0a2271c491582417c45eb178faeaf9988e00bf030cd81190c5a9cbb71bdcab092749ce9120788086,
0x2d3c832ee1aa15b8539b1290f7183b3f1847311852a80f041038144ec0503cbf302aa73a0b73082e044e60b97b1075c05f81866c1302317086200b539763b1cc4d2103305c150c04b06437138e24b8de440adc82d0123956124e939d2240f05,
0x1118d871b51a71bc249d273a0f44,
0x1881b4116cbe138845f2f9cc62b0fb83c8fa7f04,
0xf49e946132385e811962040bc9ce8203e75cab34f2c1ca146e5c844e639fe2f62eda2214f5100550fc0d0b8340b062e9aa7d017237e174a7464d74504579c6309aae38d972aee004033986e628643a000301f4371440712c8c138e24860570493a4e743,
0x1f4ba46d3e30030cf4f4e4d0236098178461f04c14868410cba22890d77000619ce0140220c04,
0x8b4c03847ceb252c84c9880288adca9706c06c230fc290b0db4444742139c078050fe856034111070cf0746e8da1398620bd1,
0x54396024c3e75b95f1036425f1cea10f32e9ccd2c1cb012becaf5300af1e314db4096963f8b60e74842484c02156ce10af202ee4dbec52b5a65405627878208242201c0a0060281e009ccb1d8e6269080c0ae13a68419d400186d6b48e5847d120db61982e0aab4a50ea2909637324440927481e2023fa0446,
0x5724b0e7e67f4f9d601439931b950d8c0536cfe2d88424b1c02156ce3a842bc8098aee4d90f3fb14ad699501589e1e0820901c0a0060281e009dc228763989a420302b84e9a1067522200186d6b48e5847d120db61982e0aab4a50ea2909637324440927481e2023faf306,
0x2c91b8c7d2e48c25868809cc54d08305c1536ce6481da2910804034080ac120493a40f03f01005eebc1f83a22430cb,
0xe403a2e45138c62788e69a7ea2b04827414333148305c153d4e0e8100d0215f0493a40f03f01005eebc1f83a45e448b,
0x24621d02206e486b9c05e0e83e3880800c07,
0x2c94b85260b4dcab01f61f3a2b0f0e6a84844038030140139aed3c8d3e1b0d2e6012131656d0c5b065a90f665e9982661b28666399927a38fc340b0b2ba0877e174e68f5dc5195ee678ec730605709ca208875149ad691cb08fa241b6ce648cc17054124e903c4047f45,
0x838050f0ee34c4513aeca18d0ea000c3155084201ce0147440bc7,
0x54dbfb0780700a7708a2e9cdb8b218388c62b1cd9d6b48e584411f4763984e1982e0a94400186120db67324249d20788084,
0x238357b3231fb5b5b0d80a85a43d8196f5059e43a818ae0e859243781775f057fc5196665b997a65d99869ab9993a209c3305c15204a7f16c1ce908490d47481e3c70886f1e11df3193209,
0x2a0991075f3362e0ebd472641680e8462e4fe144874fc8809d050cd3420c17055b91fd4b16c427cdb32cc9d1d20781106a0d203e6f02018a99230cb,
0x11f0f4b3d35ca1f104e23a748cd3c703e4201d07c852f127d8c21906d0e,
0x5ea6c05c2f738c0cb03140bd7384d5f356cd49345cd11342cd0533fccfb33bdcdf1a840030d3f151d88414c1b1420802c40130050b841150cd0d822300ac8b1025860ce73f8ce12d839d4a8cdb21092334c0811cd4ad11e54459046b6d83c010562a9a61984e7500061adc9a1060b82a065f905a0240180223a749ce03c4060c5e3bb90343506901f280050e,
0x1860fe8b0b64a884249cf3a501c6f04,
0x29f6b3fb2636d110427380f02b01a0884200703e1851d4b]
private def records30 : List Nat := [
0x5bb3490980304046006207cde9c408e0ec8,
0x999f326acb80a5121f91797e36934c5,
0xa30ad1f532320e9ab9bce7689c3305c151d20fc62917cd62fc6d07,
0x1379289641f563e8ccd46358311cef138660b82aa391c3a4700c522f9ac5f86,
0x6d8ec2b6e298fdf49e2e9142d8c102179cf1c01c793f740cb73afe6d99664e86a10054762105306c508200b13005104543356efb2094f6d10157b0c0fd88c1d308cc299d97e53832972f29d1ce903140bd5903c01088158197e41680900600810330c2021ce7300aa69866139d400186512dc9a1060b82a23a749ce03c94918018bc77720680f940270308e,
0x56a48050cbd046504d74f1da50243045e73c53a68ec6a330c21c1fc1eaf002310e323201d0a24420a5ca7e138660b82a3a41106901f1a0038e20c3636630a,
0x2a6420362841005898028822a19a108403b0778f450d3b978a8149,
0x14316a119cb32612a5bbdcf776054101cf51f1c7cd1f4c7ff204c81b1d105f5c8a220167e441cf3021ce730036189ce5c7372b7338ea0aa98aee4d90f3699501589e1e0820909a10702801aea560040281e0f002381dc229fe5b880b2e8763989a420302b84e828669a1060b82a7514459000619cc97374249d20780b84,
0x2e598e8b91453f220e74cc4d3eaa02b104121101400c0f0044d2101815c2c77dc96d11148c08287bf66b5a472c241b6cb52182313095154d30cc17054273a80030d164307118ca23992560442e39ba2939f2124e903c0340c45,
0xb54827007a6dd04742103e20c8b85,
0x2a71ffe193692e5e40383e13f94d1d05,
0x7563335287e08f0167f5cfd169801a850a70cfe060f46044de44a893279335473fcc6173efd443046260104aa4650f4aafb1a60c0ae750006185814b5ad2396120db6efb92da222189cdb8b218388c6510ac0885c7375cf97324660b82a13876398249d20780684,
0x3ab199a943f04780b3fae7e8b4c07a8350a188508c0838664c011f0307a30254e73c8c89bc8951154993c99aa5f8e7f914630bb8050383c3a023139b7164307177c63158110a40d0b82c39f2e6ef243b1cc1815c270cc17054a236c0030db4444e648493a40f03,
0x1f510ce0846145c52400cba4788af39dc3611a128a8441e883d1860c04,
0x50f3ea0bac707e0d86264a56c3f1c216b384fdd361589e1e0242201c0180a00876398302b84e1982e0a9cc96ca823712e740c249d25640c44,
0x50431884c0d8461f8522e9ce0c9272f344,
0x1789b176e1562100540f01884445e0f8200471845f88,
0x19917155b9ce922f0f8628c017f3693ec8,
0x55a462643e8fc974350268245e13866629060b82a3fa962d8843a48bcde18a3005fc6,
0x42bd0acc2a702cc0ad02dc0b5742db85743fe6d99664e86a10054761cf7088a42b0ea739e94022b452b56a558624304c0d9b9311b1cdcadcce3a8200aabb93643cda6540566455b1127878208242686fab981c0a006ba958741c040281e0f002381dc229d09370d84b91a740c00889b659144258d86751cc99a1061982e1382a1d8e6269080c0ae0927482,
0x3946558a5256f50c0cbb1c2d23dc0200628bf05ea218231b0d92354109454220340618560841108624247a0f49,
0x2112612d1b818530a02103e3bc810112107467dc7,
0x42bd0a9c2b362940b36c469a9b0dc0dafab986291139b404d0bb42a7ac5580820084570b6582966e38c6fd5d152576c82547d22534943e92bc639e303c924408200b05e051622c3c05f31a0f74e40f8ed00c340b749140b52310e0000e44004030a66f8f814042160681701a1f96a220f82f501f0c30627782101a088745b42bb47a730178cc0226290,
0x215e854e159b14a059b6234d4d86e5f57306c9a28c456273611016e922816a2e0fc4a1d904a8929a30c2b01a0880f017852022e74fb07e2dc80cd,
0x828102622ae2ec405b4854888e8cfa5d2460810bd763023a923866184041085b2c14b371c637ea0001c190dc880080614cdf1f0280843403430c189de0ac068224880780bc2047e37c1480899473a7d91,
0x558760e0586c8a053debf131120176559cb9ad022a506af4c24ff13d65d1b2576c8254494d0000e0c86e44004030a6140421701a07c30c189de0ac068224880780bc2047e37ce9829011328e752,
0xa23f32321b232f0a4adb1cedb288e8eb48771a0200d4e8b8e01e008440182b048530a0212d5f207524b0b002d70028bf05ea0b00f8618312247782101a3a2da2442bb47a0f0e602f1980451,
0x6644f7d11f6e0ee580d0570401a880b41563910134eac5e918cc749095b032c703e9182310e0000e4400c299be3e050108581a07e07c30ccd1de084111b42bb47a0bc20016980e795a0c60443252,
0x12622e7484ef11864059ed0f1318850f0d80c5f2183d02ec4ff8e3ae8a8caf747c6a16005ae00517ae85e5e092595abd4218bc4403c15824428581f81f0c3062448ef04203474542368910b151ba3d078731450a005e3314,
0x539b4e9d2a919622a82e55702df5802db6e02bd0e3c2a70de43850acc0ad02cdb0f6c440b502dcfa4608c4380003874289101706183108c208ea02f19e0e9cf01775a0880a2af5624c90,
0x5bf542a50a302139b739d2a1701a25d4618310880bc1d39d73ceac0a00e0fce94c,
0x2228b186c70b719d128a448ea02f73a8e4522af2620949,
0x5d27918aa5716074a4c00d8b8a92fe081dd25beae664a40003910220560907e146c7025d496f25a49651860c489046034208ea02f19e0e9ceb9e08005c2a0221480512,
0x58e14b95b85815c2a894f4aac8ec8440000e0c86e1582405886889046084068411d47612201783a73ae78202c10440552,
0x59a890c03da1a0d872ed0b82f83aa92a62d2fecd994749405daaafab99d2b64a5d2d218bc4403e01088158243a07e25d496f25a49651860c489046084068411d4508ec24402f19e0e9ceb9e0809d00b8545820896,
0x50170d98c93010a3749d9294e6fb26b5d2a918aa6997c2c014081d2fb5096f7089691689656000cd143c0d7f219869e44ff8e3ae8a80bf030e2e639cd826046431d231f85c161d06ba50df8ef3e18053c583d7d3804dac83cdbd8043180400038040303e9299be3e0501082605b0400f5d67f03c7681483490aa71ee1e01c028763986025946744daa413d6128a8442349fa6254082e4168158243b0280789a42088018020c0ae0923401f0c30620786,
0x4f06a04a656f0c0186ca5f428dd271854a594e6fb2183ca534aa461824a4f2a86054de5a6ed3fc5f03a4274b02d0148082074bdc23fa45a60050ff219869e50c25bc4ff8e3ae8abd425a5413e08965369220000e0c86e218bc0f80442a9c2205618096440197e41680905c1a030c1891208c1080d0823a8a11633f27612201e01f2800bc1d39d46a05d6,
0x2231b0860186e8f817e3401f0c3062448ef042034745b44885768f41e02f3980451,
0x5d338b98e7033498035c460374041a00f8618312241182101a104751422c67e4ec24423707807ca002f08033d6,
0xb07a1b0d42313007898b4301f01590a2f5d62c2f2f04e91a4b3ea218e9bb4f31c75ce9a80a61eb809a1e7808a0d1d00614cdf1f02808485538440ac3012c88032fc82d0120d007c30c189123bc1080d1d1134a11b41c858cfc9d848846e8f41e01f2800bd7,
0x1586dc1b051b8ce931158176573deb6880bb156d49013470cc664cc20c86e05804761583808a2e80003be41883660f46a16005ae0051707c0b018846034110411d4910aed1e81f2105001704002cad0078221487116,
0x172e576089311fa0146cbdb2b6e164d194229e53029be7c1c0321b9105227e989502096a4964a7f2a14a8b32a022d0680c3434368a5044104750eb01f812330fe8ac78271d0,
0x2e5caec112623f44a9089220201fd3ee8387,
0x5d154c2ebc4c0f2586c2c051d3f298501081f4a94347782248878a100feba30447dcc,
0x844dd2b46af30e453794e2ddfb72ee0d808561e0de4045a0310882080f82e81203c561b43ece74b,
0x1089a35291303a942522d64750dd41e304fff2296143cb68b8842480874f5d3b5319c3aaa02650b40e99df700f0189bcf30ac0d869b60f469503b4321b8862f03e010a66fa5e3e050109d67f17252300519d133b31cce136278a8f7d1e8950da488b839ea287f87428b2c87a049e08c439d8560e0228ba0000e0316a4966f4220c6a16005ae00517e0bd46a904f5a34128a8065f905a10aa71ee9fa62540821e0881582401802180964408e8d007c30c189de1b45280f82e198ad0c,
0x55c580806e156750eb4522e94030a66f8f814042808b407cf44189de08807c1740974c03c0a0ac3ec1f8e,
0x2d95b70b268ca114f29814ded1a844521d4ea394fea6150aea0b386545c04651681d33bee00c47806cde79860158190dc431781f0082b048030045337c7c0a021151efa3d12a1b49117073d450ff0e8516590f4093c118873b0ac1c0451740001c0611d1a80f8160313bc109423688812226b03c03e500170404f90d1ae3a60a403d7,
0x7ac68d52bf4c0805095c581b80000e1d0a20587810d046084110411d488007c3e8227826d4e,
0x58cd2b8493d02b40b36c3db1188a4a02d40b71c2e6be861ab33ec6d04,
0x2a63a96ce182c020ac1200c0111d1a80b018846084208ea3688813581e01f78f135ba840868d70291b50fa0897,
0x1d4aec3aada110a45d8224c47e805020753c461119c321b804158240180223a3501603108c108411d46d1102444d607807de3c4d6ea1023f4346b8148071f836a7f5a,
0x43618995f6fed8c97b0fb74c44140800438a548310892201e140948acc071f63f408cc,
0x1340ee1013df6e145e40a30e93d20af42a70acc0ad02cdb0f6c469a9b0dc0d862ad1a33a51305599d1508805315c670dd53388c611edd51581b8753445902d40b73e9180000e0c86e4403c0580c1582401802299be3e05010ae6be88e8d407c30c189de084da2204889ac0f00f940948f1e26b750811fa1a35c74c14808ab301c7d9c,
0x210028ea0ba7f6418c4a888be4a688b6db3aaaea4c89d73a8ac00b5c012c24418a2f7a7c9c124b2b57a807686437008eb3f8b9291803a26d5209eb094544693f4c4a81042b1d844032fc82d01200c016399c26c4f2dc5c1cf5143fc3a1459643d024f04621cec2b0701145d000072200611d1a00f8618313bc368a501f05c330b,
0x2e48af9f41612a40d04440d2201e1f74068389,
0xa54e8a954985d79ef260792c36100580a3ab25208e223694c280840fa54a1a3bc068222069100f1e283a02e7dcd,
0x27b0e59a218b7814de538b72e5f0749c366a80ec958c33a3c423f27118c5604423994838000072201f02c2b0482358c306244823042034208ea28458d1001e01f8120e9f02742027d8113c14088057,
0x4723d90c5619ca6fce9b2b6e160572aa2a9944a8b48b03a8611f967c563b3899a2f8c62b1380884790f8205e0f20b1e883108c110411d45080f00f82e812a3c1d39e4e87d90c20440080d4,
0x29d2d6c691db1a276090ea042f2c417285be16d857a1538566c528166d88a02e1b1811634669526055284ae12df0c1972b012d2ea5b704b29286ea6df5732916a1c888eaf9d4eae816e922816a4621c1e1d8df1f0eb3dcb96399c26c4f1a8f5c4652d1f48c151efa3d12a1b491438ce3113910c5e3ab6a409033f4c4a81041403c4d2102b048030041815c3c038050ec73008190dca6420103b0ac1c0451740001c88018530a02104c0b6081241f0c30620f00f82e075301cf3527c09d00b9014308111,
0x1300366cd4620e901d6e5e4a6e164581424c0a6f68d5d6153210080700f8a66f8f814042759eec73384d89e2a3df47a25436922756dd8560e0228ba0000e0314812067e98950208280789a4205609006008302b8780700a1d8e609816c10040c86e4402483e1860c41e01f05c0ea6039e6a4f813a0172028610,
0x16a04ea110a43c0226f0c02b018844910ff54784002e7d90248d04603cc,
0x27538125231a77d5cc1166ca1c98d53270711ec5f431122c7716334eb2c35da0745a40425da5425a954257b4c253af884efd058028eb18942eadb000668a1e06bf90cc34f250789ff1c75dc5454657817e061c5c6c13023218eabbb10e151aac338fa1c0c43d0454e52a174e9ce380cbba62e89b548228c857ad4e290d0468522bdc240878efe3ac01ecfd9c4c4537209b2a01f48a02b2d04f0f0411d821018121100e0501300c020140f02c0107c3b1cc4d2101815d820c04b1b49109454000070643710c5e2201246803e1860c45,
0x59056cec9872d44669e50cebbd4504f827416fc1601a1f8ba229dc0000e7a8c82e46282e54742890ae81ae1c6c60259101a00f8618303ec05c6]
private def records31 : List Nat := [
0x4d81180c34300bf5a84ff72d7c8693450f64162e180967416fc069ea320b918a0b951d0a25198016b80145dd696a904162d1ef384a2a0582e88a77000039101a00f8618303ec0e86,
0xad4900a180408c49130eb5de8eb48345d114ee000071905c8c505ca8e8512203401f0c30607d85,
0x10890a3731cff175b5567b0802a81a170c5dbf0ba5388a7414c61771d670c8001b80e440248d007c30c4,
0xb4f2e25f5c28bb6422da0074108bee6398c112146ab1fe2f6214401543f0342e0b062ef417e1748f29cd7115e718c238dbb83012c251500001c190dc4e03e3ee0c03,
0x4d0100ee1a911fb426439358c6a8ef00cc22a4885588c27885e020fa54909225852aa5139bad10a3558ff1200aa2310e2703c75c40c100ca6140421a05c07c308fb9de0ac108221c645e10017906028ebce,
0x15f1ac72c014586dd8560e022bdebf0000389c3ee86823042104eb86,
0x2355a02034de6850477364454a23e2d3c5323ae64621c4e0782c6ec27f88b622f98c288eb147198610104905b64b0d295a05be172ac42f2489526121121467f8aac400b8553aea530a021018023ae23403e1847dcef056084110e302f0288bcb,
0x12b144492f04bbf3e71c02,
0x8fee3fe8fe24008fd64098fca40d8fba406b3908c1c0113220e4c487,
0x11d5475b0abc2ad0ad42bd07fc2a9ee02a307e4c892f0cac58e25b8994b35f30706,
0x40030044743002483df808432b7529b62d5d7d1d2474f1d847631d947891e447971e747a31e9dd7b690c8f3b9295340c95329c403f552bd1aa66a62d0611da6f22148ab030403109b0fbe81f3997371cdc6b39334778210448e20bc200680d4050da16e45c9041e2b304407591132114da1c,
0x993e9c4992e42590a27d390ae1c095b61c3b16a1c7978687283f3dc0d060ab90bad86b22243090be454bafed87b622e28a7723eabdd975395e214790d4210058619b0034d8297d5ccf60b434aa69a9f6b98e999b7267a6baee16deb04b0d295a1886eb7927249fa7162298c04b1188720be4029381f078440f00e0143b1cc2b048030041815cebc88a22c1d0561c56475dbb09fe22d88be630a221dad1c661840412416e85be172ac42f2489526121121467f8aac400b8553aea530a0211d81403c4d2100604c0b608023ae2340491a00f8fb9c605e0507,
0x10044009000540d16dd8ab07f503b55e9b4452b10680186,
0x400716f4011ee000307e5d836c3efa4fb5e222a6d06e146a100e43431a3bbc06908835e17589c05c116fd53d9bb5e759704fefb42803a492cca870ff3673466232e1944603af21a3ca240802c66814bc1984d37344b8f6317cdc1c8fff0d8be1893876068e33162309b4dd85e0222013fe38144524248951c6045b4aac857b4e2117d309318ac0890a33fc47e170e81a05875bca0d281445327fc4512310e369220c86e218bc2703e0f0881e01c028763985609006008302b8f82a956201d7529850108ec0a01e269080302605b04011d710923401f1f738c0bc6,
0x29c17ce02c76cef8c027b5651262d0d1debda2a5088a3d3b2844f82887,
0x47891d947911d8479775f479d323c7a332552bd1e9e9875ed11f690ee340401aad03931af008a922159110b6c2df0b742e55885e68cedec53dc0dcd8a90ded8b53d4c38fd60961a52b44e0be1c8f6cd3aabc3743fcd94328b40e9d87db85dfd785c116f4007004493903040329850109d79000c67b436cadd491b0f5036fa07ffb807e41f0c23e6e6dc6c13672a945719a3bc108223ab51e91c039328460881387e7fcc881dbe40801a0df27656622a0,
0x4be4e07211e4f611cf3411a6f04becff36efcca0e8a05c26e9c2098ae1040741107e406ff85207c7c822cc,
0x6f03fcf34328f60e872761cbe4e10c5822f64975f2d393f73e67feee9d8966869b660695114493f2310e36922417c8050f83c5588075d4a6140420302605b040121c671889c8862f3863bcf7e941ae7406025b28caa92a198e47984128a8270ec0a01e269082205609006009d710c0aef801ff4e2c453d7b6e177c5c116f40070044003ee01f90920f8611f705c01c9902204e1f9ff32201c0ed5a2727c8100341be1140f16,
0x58bd146f58716496108c69408b6b41847dc8901a756b2c9907e2786f84503d45e050e,
0x9ec39669d55e1ba1fe6ca1945a07477ae2d590c02e1a86c5f0c49c3b1e6e38d2973b1baf0b822de800e008bb1747044e66076ab5630612191c75caf681023129a631244c129e4a884495591e600b63eae8cd1bba2a97ee5c985d78981e4b0d8401602858399dc043f5459d4f3adedb1b4910945407c3c4789b13c0e0143b1cc552ac403aea530a0211d81403c4d21002438ce3113910c5e3b0ac1c0451740001c0604c0b609c31de7bf4a0d73a0ec28c04b1382b04803004eb88605703f20018491a00f8fb9c600e0747,
0x4ff332af00eb3458ef1866b88660f66b2f46283e381c92fdcb947d431530baf1303c961b0802c051d594b8dc0d8be110621abd382fecda48800038321b89c3ee2b90d046034110411c651ef154220691007ca000e0800552,
0x6d01a8e41031a343c03b8885447de29902dbd61c690b7e8e6602e53319a588c258ec5e0203a491ce73292a8e22a4bed39b6b2d47d4315a334c2d3050805b5808c438da4884a2a09c0f83c15824018022a9d75298501080c011d7129047111b4bfd2fdcbf12fb4bcf75e44514e2c45323a0f8611f73bc108e328f508da00f80e0800504b817116b04113c10fc0916,
0x16e84e2294cc66ec5bc374fc3a050b40b1943caaaaf33acb9b6369220c86e270fb8ae434110413fd91003820097116094c,
0x2985a607f8a84ecaa99080ac1200c01154eba94c2808406008eb8ac04741f0c23ee778211c651ef154236803e0382001412e05c45ac10480895,
0x4146eec207665d971ac4a41aac4711a9c46d009c02500bcbe6d83e0105609006009d7129850109d67f14823a0f8611f73bc108a41c67faa3de281c03e038200145662552,
0x4cca38c2763c08089c92087dc696eed2a673dcc7428d309319ec3fc5d3f4c47e8050206d84a2a0321b89c0105609006009d715208e83e1847dc2101a290e95d59c65960700704002808d0,
0x58bd146db84285c69258449f389cc7a504af319ec3fc44a75f04b574fd311fa0b012ec14128a80000e0c86e2700a0105609006009d710f3da05208e83e1847dc210823a8e94e301c080ea5598221148650,
0x8d42c00d362d0d2a999b726c549ea7ac51c66185d70104a692c24912a34a255641fe2e8aa6175e260792c36163b3ff0001200888a2db27162299102b04803004df1f0553aea530a021018023ae37d11d1a00f8611f73bc108e33c510e0715d90801c101d4ab30442293,
0xac360a261f42616190dc4e1f7434110413c59108147,
0xe6d533b42ecdbb3a80fd68ec9bade1f151afa3d12a1b491438ce3113910c5e0006eb0902d3ca027d708b622f98c1121460cbf20b42ac402154e0f0d5209eb46844094546397b69cf770c779efd2835ce80c04b6709b13c0e0143b1cc7f8bb46a43b22ec2b0701145d3b0a0001c4e0ac1200c0106057154eba94c28084760500f134840181302d82008eb88491a00f8fb9c600e0387,
0x4ac769422428cff1768d4876445609006008302b8aa5588075d4a6140423b0280789a42004761583808a2e9d850000e2700c0981675c7040923401f1f738c01c6,
0x46a11a6d801a545a6e4f80146d8b93d4503bd62e6a3901f331d9330901369e408eb892116d2a117d309318ac0890a36ab1c065cff1412f6429da3f5b4ea71488d1ee1205d675bc4a2a03e22078e4168ce1362781c02876398aa5588075d4a6140423b0280789a420048719c62272218bc761583808a2e8000380c09816c13863bcf7e941ae741d85180962705609006009d710c0ae2f0dda775e44510923401f1f738c0706,
0x11d3c7631d247891d0c79120f4797210c79d4a553891e8cca71e9e6675ed11f6900c100ca61404207c7cd9c9de00c0883f3220761a00a1b406c4b83516e0646512,
0x8e8641e8e92421a52a9c49f300c6d09716e5e72ec7,
0x13931ab43c022a4885218485d215c851325cc9f76b474f1d8d3bd1a840340ee76ac37f0e1c38f43949390b742e507c7cdc6b393347782104400c0883f322076100340143680d89701f2f8280b70381220c9a,
0x13931ab43c01a88a92214402184d02174ee215d11f214666325cca7327d2c576bcf6cd2f03fccca0e9d87669986e4c51b6c458bdb988c438da48905f2014862f09c0f83c158243d44bc375e75e0dfc3870e3d0e524e4451ee01ff445db6db85df4c156a430462602db0b7c2e5258694ad156201d75298501080c011d711a00f8611f72247782128f00c4c81107e7fcc880703b7c89c8450680286d00f97c140acda,
0x280ff74ed880a6026ac40228bc862b466eb78783c438ce3113910c5e3b4f674789b13c0e0143b1cc3eaa491c129a4a8b6c1da807eec5e30af698c117984a7d9002de8d97346e1f1b4916b04b0d295a2ac401fe3471986101049254e8ad7879058985a60b0dbb0ac1c045174ec2800071382b048030041815c10028583995453ced4954eba94c28084760500f134840181302d82008eb88491a00f8fb9c602807c7,
0x58bd146fbaf734ec52f6b79db3d60961a52b475bd56203863bcf7e941ae7406025b28caa92a198e47984128a8222ce8f1362781c02876399d8bc615ed31822f3094fb2005bd1b2e68dcff10f8da48a8e330c2020924a9d15af0f20b130b4c161b761583808a2e9d850000e2705609006008302b820050b0732a8a79da92a9d7529850108ec0a01e269080302605b04011d710923401f1f738c0506,
0xb15681d89ef7309f7dd7b9a76297b5bcb2d2380606c0785,
0x43a329d873fcd9abc198cd12e3d8dc1c83643171c76df6e177f5e4c14f5136922218bc270bc375e44511847dc5704410451147acb48e0189902204eff8073e44e42282013f12e6d16,
0xbb06d87df49f68b7ef16bc454a7f7da5a0301874dc28d50d194204487f99a072335781dd8d3319a349e025c7b27c6b11b8390bc1b218ad19e380cb90c1f0787c14c28084441eb00f86129e7bee36098313bc1582101a088430a228f00c4c8110270fcff80707c2eef913908a0806f89f89736a07e1,
0x27b0e59a755786e87f9b28651681d1deb8b565af0b7eec181577d5cc05cf74057e9cedbdec300bb76edc97c31270edad1c662d4ec5984864718c01023129aaf6a48491304a792a263255647981100b7a31fe2e8ab46f9726175e260792c36100580a160e65516753ced4bb4f9470d951de7493b10e6fd432b0ce4a0c71c0c435c8f115393a0c2174ec2badedb141a50288a64ff88a23012c4621c6d244251500001c431784e07c440f02b720b4048030041815d9c4789b13c0e0143b1cc553aea530a0211d81403c4d2100604c0b608023ae21246803e3ee7185,
0x2752146521f77568083,
0x488578bc06e156217b1a392d068ec6a07c309c6842088da117977080630a,
0x199031d6e0d1b3474d2b34c7f434ddca690ee340407705a79eb924116d2a117dc694c24c675642276ff1cbd90a3f6d0cdd3a9c521a07b9fca7aa87317c2c014e18d3d586cef3350dd8df8d4756250ae0e06ba32228d214c1d0968ba9f01a76f556200aa75d65e6fb38298f8e4136100c5015968278783b042030242201c0a026018040281e0583c009d710c8001288c180fa1b80e2a10e25918270763989a420302bb0475bc248d007c7dc4,
0x1d2a22848611f645e4cc4,
0x400522d8607c0503f1de044e706,
0x36a1a5043866f90c1ff544124200140a8ac85,
0x2984f8a1010a63327082c80030c6f40a39c3c0f140d1d61040889,
0x17019dfdb8863d85df192f5e4835a25634ee6be83a2d2020f8fb04408005159b9c06208c0707c03e228c,
0x13fa46b7181ee1afc969c1b9fa21dcd3df4a8d011df4fda6e7a3a85c0e29510f3280c62b2465f03a6e55ad72c0b405202081dcb29a5e3e0501e0427601c0980656004028160083e381dc22800742544618dad29a977725c216876398302bb0426092256c620db6867f5dc5092308fb0422801102003b45e4049cabb08c420e,
0x5dcb76020560143825e3f6c8a298f8e4000141686187810824d281c098064fdc040281600bce479842e858773c76398302bb04248620d8329727467f5dc5092308fb0422801102003b4c68bc80939576118e,
0x4c2020cc0691c5b8f7b538c610f040151dd10ca5c67f5dc5188361a7cdc1a65b271a52e1a46820c0ae2482483e1847d82114031a1102003b4c60f4c,
0x59fd7714611f68ea8bc4,
0xeac666a50fac1880ec181be0fc6d45,
0x245000821b0cdb3bbae8e51c6618404034c223de73b84903e3ec1001da630280c07,
0x5a65f0802c156052b408294001dc7258d867501f042028868ef01a0fce708,
0x4d4334f4d4734deb834c63234acd213e8d1bc79180c765a178fd3c898e16045ddb447d24690a614042c33f47283ab07c7d82103b028868891de08c068381943681f8e,
0x7220c74d1d580d2b508d31530d37840d3d760d43560d47382b822a32000fa039183ec11838072104638da3cc9ecefa7339d0440b0e,
0x1669c1b761c6016636eac85c7177f5e193688777f163bd43a6e5e1c2a3d9c7d1887a086369c07703da4f0f8ba96a549c8fb0440800f0188460e01c84118e3680ba003be9cce750,
0x27dbb9d271032e631580a75011040879b9eeee59343e53b1752b07029845284002c8c33a8ef09a429814deb71753e03404184661488e1d4eee9240b00844720b4048d214dfa3952f1f0280840f8611f60841102003b078050189123bc1180d0703286d11,
0x53e34728e330c217808c7a7c24924978f8140420767783919036a09c6,
0x14f8d1ca38cc308081781a1a25a8cab8351cd4334f4d3734c4d2b3485de53e8d1b461b8311de36fb0c298f8729a4140ee0cc478108543401c098400180a0583c009dd91d8e60c0aec10924902483e1847d82118d0881001da63078050c,
0x4d47350eb834f63234de5a34c46834acfa178d1b4613e36e0c4299be3e05010a8e470bb9de08c1c0394e63806d48]
private def records32 : List Nat := [
0x173a5ad7065c14ea02043ce10f29d8560e05308a50800591867784ba010a6f4c0d2107c308fb0422801102003c01c0c42b0460341c0860721046381307e3680b96,
0x186a24ed19a0e998218ca171c64bd78f7f4fa4a970880f1d780e15c20817b9c018abd58c0c0440b4e,
0xb44a9978b8f1c09715ce715981f04a9cc7,
0x17ba9c762d0ac606a1e2183d283fae5044c008880c9c0ae0ac0684107e1301f011052826b9dff0a402e22d2,
0x30d76912074cd194cc1efe2e3ebcc69b44a43178ef6b52f7d5cc7d82203c75e0385708205ee70062b3044228d,
0x7463fcd9173283a281709ba707baf0a733442b181a878860f4a0febb6a77cc60259ded36980081a97beae6168e2ab0144fb5cfd318f03d9ad7990221c9ce964358e1170e8161deb77a511f471243003e01088e416809006009a42985010bf4728d2123a0f8611f6084500220400760f101897270ebc189de08c0683819404c7016,
0x27dbb9d271032e63029d40441021e6e7bc204d0f94ec5d4ac1c0a6114a1000b230cea0080f8610420880f10180e0621582301a218209df3cc948e711,
0x26a19a7a6a39a6f5c1a63191a567d1a368c370623bc2efbcb4b71740d01061198efa9a429814de4918044720b404803004d214dfa394df1f0280844741f0c23ec108a00440800ec1e20312e4e1d78313bc1180d0703280995,
0xac761d334653309ac8b8faf31a6d12bbe2711ec63040390440a218ad1a999ac035af6f6ad7d5cc2d39d38a438944a7dae7eb573ee3386f4c8c431e69ef90c6d0c07d1789112c8c18044348530a02130221d5e8c02d9a364741f0c23ec108a00440800f1018972702b90d1123bc1180d07032809cda17e0fd2fd502470480b1d,
0x21d2c76654389ac9c4ce1ec63334c404039044cc10c0a218ad1a8b8e325ebcd6bdbcd12a07ae74e289f6b573ee4c8ad5104403e184108a00440800f10189701c2b90d112034208139b40fd2fdce2a048e0b57,
0x21d194b1da6b3af31a6d12dcd7d1f608825c070ae104e7159a8f03e088062760f8228f,
0x3374e0b83dc505381d2145a0d42ca307b5575d9d6d4effd5871334781ec63040cc0e411028ef7a18ad1ab00d6bdbc2d39d38a4389f6b9fad5cfb8ce4c8c4063a430c0efd9784b3bfb946554950cc723d3930860110530a0217e8e530221d591d07c308fb0422801102026307880c4b93815c868891de08c0683819404e6d0bf07e97e0b9b,
0x1d18ff3645cca0e8a05c26e9c1eebc29ccd10ac606a1e2183d283fae1836a259df377b4da600206a5efab985aab014253d3ed73f4f03d9ad7b22641c9ce9ec990d3a058780544604511f470cc3083ab1780877971e9f1df997b0c298f8729a4140ee0cc478108543408807026100060100a0583c0083e1d8e60c0aec1092490442f93825f497525b495b30036189de7774c2483e1847d82114031a1102003b4c60c4c,
0xa14350b866c1e8c122544c04982d36cee7ebbaeeeaa394739fe661c46118c040440d0b82c3088f79c630bc066006c220c4ef3bba61815c4904907c308fb0422806342204007698cb,
0x4de4e5cd539e1448ca046d9cd572434fb0400766d26538d9f60c08,
0x134f4d4334dcd4734c6b834ae3234865a9f01a020c23311c447e5e298f8690503b83311085434026100160f1e073e88c3534ccf3474903991e23115a6c0a8129e0524b040920f8611f6084500c68440800eca,
0x2582f80a34c101548deb9ce021fc5b108a22c80030c1081d03108c068de3b07380389,
0x13c82c5e014783e808886a444a904e8146,
0x1431472bd8bed39383db868218673bcd25d4bb7e60f4dc9410b76b8d27c8603e653f7ffbba912a2d29c070fb68299d03f8b621008308cc4727c978f81404209816c10ac089e0d0ca5c9d19fd771404290ea092308fb14008810018a2f05c6d0450270fee74e,
0x1782dd4783cac08808308cc2911c3a8780700a1d8e69f25e3e0501082605b047834329727467f5dc5010248c23ec108a00440800e818a2f08c0b8da08a04e1fd0,
0x37b69ce0df0c85b9de6c1eefc92eca10435c693e4301f329fbffddd48951694eed8881118c7131aa2f39daf08bc1b8f1a426959a6269b9a7a6a19a8f5c4646f6887d1f2e6a69a3b322b5440083c038050ec736d13a0652e33faee2b58a010605714c280841302d824b4e807261241f0c23ec108a00440800e8188460e01c8c802e3680b51,
0x19ba705c1b372803a750dc1b0f8a61404209816c10249f60880c49e02e369025ceab203e03cc,
0x3384dceb2e0b1d9401d372e538de19a631c4334507b31b53662c33d58711e07b18c390445f0889c203ef0aa18b7b69ce2cf75a5380e1f00c01060570f00e0143b1cc530a02104c0b608f068652e4e8cfebb8a020491847d8a00440628bc9e02e36902547acb04ee74f,
0x1318e20898d51105e776dced0e4f443781f0424348bcef01a3686010239c9aa1f8c,
0x2f05810561841119852238753a81081d03108c068e32047381fc9,
0x218e9a373231e67cb94c280848bcef0460e01c8c71b49f73509,
0x431d990d1b34751798e3693944,
0x5e19786c0407c1081d03145e7782301a369354e3180408e70e,
0xbc2ef10bc1b8f4f86909a56f0fbc3a6989a6fc31a7a7799a870e151fbf1a8ece3e928570c43d0d7464431b4301f45e2444b230f098083c038050ec734e8113843e194b8cfebb8ad628041815c534bc7c0a02104c0b6092d3a12a4e41241f0c23ec108a00440800e8188460e01c8c818e05c6d11,
0xfa5d207231831aa810bcb80a2f99334cc007e0f85bc7,
0x5a6b69c5113439c5c116fddc5788611f645e5b97daf51149c48,
0x5a6b69c50193d6ca0b28253593283a58ed9a6605c7d79e27da87631d96ac1dacf03d87731c87792f8c04e036ad144fa5077f0b1501325843910b2e3050158d540b4463ccd1b6e0fa460c4788611f62801105722f08c1c0390823a86d5479c65684201e2c357607c4c07e044eac3e3052dc5d9c,
0x2d35b4e280c9eb6505941297b9941d33bee06dc2efebcf138ec63b2e6c3c4d4c3c897cc80f2e3908878044de15885a8106119816e8f3a1d4d1c17285c6c08ac42f3c52f13c4a3d18f0bd62ac3d38f4a40154ebdab810028d6bb3faee28faab020be4028000710c5e6886f31e668db70df1f0d21f48c188530a021489a503e1847d8a00440800e85721a45e778230703286d5479c6300811ce908078b0d5d81f1301f9b,
0xab8101540a21767db959d60444ba9484b79d44b3bc56862dec851a5a738b27cca7efdd6941f00c01060570f00e0143b1cc532c0dc37c0001c624f92f1f0280841302d8263d86394f068652e4e8cfebb8a0204907c308fb1400881001d03145e118381949486d547acb04ee753,
0x51bd303ac0d89750806225b414776dad7786de2d78367c3484d2b34c4d37e18d3d3bccd438737e351d9c942b8621ae8c886000603e8d1b580bc03896461b8311e239c9d09696e010780700a1d8e69d0329719fd7715ac5008302b9a429b0cfd1ca6fa5e3e0501082605b040920f8611f6084500220400740c4230703280b8e,
0x8c0a3048ca2307b1030ab3830dc38f15deda738b3dd694431786203e1847d8a00440800e85721a2248bcef0460341c0ca108300261021c673a6d561abb0fcb2db,
0x18d05fff585c7411986a99a404e24d60f6a3872330be3093802189142d4583a01a9104a2a0607183c615186e1a1945886721c218bc3101f1401b4100188568e8208179b5564aec3f02274aeac3e28e0780394,
0x5dc9189c20d85a371b24ba82092500201085640f46,
0x1f204ff143f8c8ba96601462d85af588470a34021dc917fd0a911060708860f3d84ac18559c78cc61b87088018020c0ae298501082605b04428f99128a8311e3516156eb05c0682483e2803682003a0631d0179b55641f8113a575aa390,
0xb4d6d38a0327ad9416504a5ee65075da1e262efebcf138ec63b28f123c88f2f1c05ba3cee6dc605ca171d4d4b2c45f3205b0bc39108a029e0042026de2152a27b1229cd845a1f044e10f8b074489ff1a48510c5e3c4f12f58402b810028d6bb3faee2808b0000070b80d0d06f688c799a36dc1f48c188308fb14008810018a2f08c1c0390823a80bcdaab258a1f9d1bab61e0515,
0xb4d6d38a0327ad9416504a6b26507477ae2d596bcf138ec63b28ed63b98ef23bf858a165c60810bc9f1d1c66185b501156216a781ec600e51506c5f76431270f1cbc6e3008d96367bc62f13c4a3d18f0bd62ac950f4e3d2900553af6ae0400a35ae1f008cfebb8a3c038050ec730b0341d02e0343eaac0692147cce9482f900a0001da21bcc799a36dc37c7c3487d2306231c2030041815c530a02104c0b6081241f0c23ec500220da0800e818a2f08c1c0ca02f73a1f91,
0x840ae0285530da85db68567581112ea5212de7512cef1d800302c0077fddd544dc189a531c2c738342e3c5edf14c7c064281dc198cb9794e9b40f0210a86833faee283813080d6280c020140b078010ec7306057608f0484907c308fb042280634220da0800c4b,
0x122800742586d28d878d51a4054be16d0e22f9cc62b2f267f5dc5092308fb140080f3917c7d2107f0a,
0x4f7b3a8442902278fc5c161ec5b8c5d538329719fd7714248c23ec500203ce94c8bc8,
0x16111e1604a3f75b07907ce3185dc78f5e090c0ae0920f8611f6084500c68441b4100a,
0xa3cc279c2c004251fbad62b604741f0420748b85,
0x3ab199ae1ceb06237d2751481118c710b947198610104216c7f39fe6006c5c2000d2dca718c2194b8cfebb8af228605704907c308fb0422801102083a060e74b,
0x122800410d86791c440885c3196e3894e73fcc61770c00d8b8400329719fd7715e450c0ae0920f8611f6084500220410740c0a,
0xa68ac06942d31ce2c03e1847d82104420e0e80703c45e8682b0460340bcf,
0x1182a270df4a7914302b9e490920f8611f608450022041074e74a,
0x50a69e4f994fde4409250022041062ac86,
0x422fa0c6050a4754c203a9dcb776c16010a6978f81404207c7d8211400880381e4889520c4ef01a948e70debc55660512,
0x30c1c51618c95044553c1bef260efb888f28bc9eec2b070114003c16a230cea3c9ab7174f2594dc80a0b40f0210a8121100e04c2000c020140b078013c92194b93a33faee2bc8a8d1806c1301b08c5c1f886200b62d4f21820207d8ec730605760807a81ceeb781daee18491a00f82114031a1107,
0x48a0010436181f3ce028e704,
0xa14e19b4f23048951694f2a8881118c7139fe2e0b0602dc1b29c5c064804b8f20b3faee2bb863084907c308fb1400608bc7,
0xa14350b866c1e8c1225452639fec229c4eeb98c60239470441b198220c461300eec8102d30720d0b82c3088f124253c8ae7eb60f2bf9c6308605704907c308fb0422800c07,
0x2463b8248191520f8610420886302022f2eed409,
0x5a3b231fc1790ed91b85569e2796e8a5993a1a81f0c2084110c604045e5dc8,
0x61838a2c3192a088aa7837de4c1df75b8ba639d247974329727473a53ed30036110620114407c308211400621582301a088430c60825644202003c7380552,
0x2bc3c079260162840a29858794be39ee111584d0bb034d949752b092e9d470410eedbcaaf2f800b230cea0080614c28084f97fc34ac880f8610422800c4ef0560341108618c56442162840078e711,
0x2fa3d05479b4f0ab49f2a5eda770c779efd2835ce80c1510ac1200c0106057774124fb0315644f1ce80f05c6d09,
0x5d8562103814c2294200160039b8311e63080142c1cc123d30122da35bdb4ee18ef3dfa506b9d02e85c0100c15824018020c0ae299be3e0501082605b04ee860a88249f6062ac89e39d01e8148,
0x5c0677f6ed793c345640276ebdc090e9a212d014808203a8a41847d85721a0881009d09102880a09aa503e08ce,
0x5e222a58fdb42b6b63b0e2b8c40a967974b6791484248089f1305090a9530808415c799dd8bd958d38e0e188a3bcc86000dadf9602f00e48a506e0c46b9e63740ba0f8040305609006008302b8a61a9be978f81404209816c13ba182a2231a3d3c1bc089e65089c21f848ac0920f8611f60840c4c62b20800f1ce80f0280b8e]
private def records33 : List Nat := [
0x2f11152c7eda15b5b1d8715c62054b3cba5b3c8a421243511d07c308210443181001e38d36a6f0b,
0xb75e9d0874d109680a404102b8402152043cd6002c0073706231c20d3cd275148113cca311e01b378601581f0080614cdf1f028084113843f09118d1ebcc2f1abc9e7cca7efc82d02b0483c038050ec73110030041815c1302d823cb21241f0c23ec108a018c56403c9,
0x1adad0b608a9ec1e26d3c0bd1841082218a078e35179740745b8a,
0x7b0b638aadbd263f5e6fe92304910279753ed79b48c68f5e6178d5e4f3e653f709816c10881e01c0287639856e416809006009e590c0ae1a82483e1847d821140318ac88,
0xf616c7155b7a4c7ef48f37c6092204f2e8d40f8610420886302003c71a8bc9,
0x5a3b7f05ed91b85a29664e86a0886302038d2ee5bc6,
0xb256810b3c625cd7d0c23ecacd1716e6a20b47,
0xbbb675088523bee982dc5d4f80d01061199476b0c95c4402018534bc7c0a021110a44183e1847d8210313bc1580d044218abd5883c45c6f4b700e6bae713,
0x4851215c2af0ab42b50af5a730a9c4ed4bd494379e485d6c34861217c88507c308fb0420627782b01a08843157ab10788b8de96e01cd752,
0x90a242b855e156856a15eb4e615389da97a90bad8690c242f9286308fb16e73ad445,
0x3e0634b11c82f5a0d1d8d40f821044318101c69776b8da09,
0x855a1c1856a56b857a934854e308b739c3620cc5,
0x121448570abc2ad0ad42bd0aa4f67212de810e2438d217592b6c35b0f6c45e7d218485fb388a97f0611f6284abd58a2e2dcda48,
0x2ec3b96ac0407002845372a31000e8486d2601c60158f3ebceef3d910af3fbd06f3aa4849130d62bce60b008440182b720b404803004534bc7c0a0215cd7d11d07c308fb0422800c4ef01a31850959840078e34f,
0x1789e773ecacc168c22dcd446,
0x5e87568903438611f6566e1c4,
0xb4cbe154582540a45810430ee59c4f0598c5602c023a8a2000c30420621180d0823ace701d01478a7f0b,
0x153142f293073dde0d089e8b2685d8292ea560ea381ddb7954000c8625918675124972740db4a79759fd7714dc6e4d2e7a14040305609006008a6978f814042231e8923a3401f0c23ec108a00313bc068c6142566100e,
0xc30714586325411154f06fbc983bee223ca2ec2b070114192dc5d000f05cb93a31cea230cea33faee2a34f26bc8a601b04c06c2317086200b53d1af38c78533ca7c826c280acb413c3c08406048440381300c020140b004f2c8ec7306057608eb7bb861246803e0845005,
0x4e246f4c62b022111ddb786c04031640018607c108189de034089ce1c64080e8a,
0x28c1f4ad3c3b323c32ef2e3dfa61888fb94d21dc680808e3cba662d4612180408c921244c3d22f06cf898284a6794ac1c045000b230c1e008060806534bc7c0a0210d007c308213cc45f222548313bc06822081044e70f,
0xefc779ca1c335da70c1dd545a53d2610183a0a6c4d3bdedb86399c18469b18522b13c3c0480e04c034ec020140b004bf18c2a70652e4e8cfebb8a3b1cc1815d823adeee1974b73a03f3d1e1246803e0848bc5,
0x1b7b1cc5338ca13615b2a278242201c01a9202802a1bce6391e129b0f71e956107e7a3c76398302b8248d007c1084,
0x2850d42e19b07a3048951498c22b9feeeb9c48e51c63180663001106c610b4220c404700eec924d51e968230723f0342e0b02c5b088f094d85d0630f9c1241f1f60608b85,
0xa9cb70643f4b8f2bb3faee2bd3263083c141d8f4bbb86eb7934840491a00f83,
0x16180060548a741842e9dc0600b82,
0x6643115a460fa8c8d53d118d59f05d83e1b697e8bc6,
0x22c5a3ca3095173607babd3e7b4d2c7f058a5b059718108810102f034340b0f4ef9c6ab8f80803f0740c03,
0xa6eb0e17c2ce564da230a7b0ebc79ade4c8344a81eb192393b924be9e1d912bade798f05bc36a23a87e9938cf5104b9a346c0181302d821d81403c4d2103c038050ec730ac1200c013d424c08c263d361815ce12d87e0782740b8124681060f92fcde02f50c0b49,
0x61c4dd59cac8f353d875e634da25ecbcc512e6be820051ad76326226d87e010188440800bd4339c0fc03dd7ab38f4228c,
0x43a280ca5c0ff39b9e6646dba57a9746347cd2734bcd3534ecd413524d173444d0b340c20d68be1053ec6d2a66b5ef22f98c91c9dc925f4f0ec895d08b486f3cc2b0483782de1b889b6511d425cd1a3603e0100c3b0280789a420780700a1d8e615824018020c0ae2985010826059ea126046131e9bc11c25b0fc0f04e81fb9617060258da489ea30923408307c97e6f27902f50ce70a,
0x154f43a870ca670ff3621e61944a3d5485ef15c11041286826a94da1f703a4c9f60227fca00e,
0x7b807e41ff1d0fe020f4add210d8b54a6c74975f474f1d85d794e2c93b2504c8f32552954b14ca74af698998945250db0fbea5fb9d368acc992fb5ea5b88,
0x17aac7631d9476b1dcc7791dfc7851e94f0975edea934cc7d5d18d3bcb8d41af0d493c8d170802c344414342cb03415cc33f6a833d6cea79ee177760a706a757a4d277246ab292d41abc6b1088f594c258e1e33d2b209512535ea732bd39dd10d538c886417cda180fa2f080548896461ea30f8042200c1e05609006008302b8403298501082605b048f1362781c02876399c25b0fc0b17a48c03a70e8439b0b2cd5b7a84981184c7a6c5c0923408307c2e92fcdb4f805ea18a,
0x1ab36a3c13051c85c764198b58f0b7036e17746a7b39dc91aadc611abc6b13d6584be30caf4e7744354e32180fa25918230fd368f478158248f1362781c02876398707096c3f05a600f9d468d86ae4ec0a01e26908018027a84981184c7a6c302b8e817152092341174bf36d3e017a8348ee74a,
0x39b54cd1297c2ee8bbe391e12ee49e1d9379e63c16a23a8f578a86a90a7e3018c02f569d00604c0b6083c038050ec731dee2b04844384b61f82d3007cea346c3572760500f1348400c013d421815c1d387421cd85964c08c263d361246822e0f85d25f9b69f00bc9,
0x1ef360786d30f7835305083a5319df841c00836e218140c85df192f5e28a4a6b6e565c9d0da689503d6325a97772462760365631c380f0b788a6f0c02b314001e0bca164619d4ca8fd32719ea2292462863e98e8c91e969842e9eb10f8042200c1e056090a61404209816c13384d89e0700a1d8e6f704a6c1c25b0fc169803e751a361ab93b0280789a42006009ea10c0ae0f043a70e8439b0b2c981184c7a6c248d045c1f0ba4bf36d3e08,
0x21d33be6510c97b8c97af31a6d12b6d735f42b82208203ee70488145660883f0124fc228d,
0x39d555a33289879681d140b84dd3838c3043e43057451d92d9b374b4454c5f0ae2240684110108091c4881482608813a0212c22cf,
0x76e7005df7ad5a257add901c822786d0c57835305094c84020050326e565c9d0da6325a97761dc956062380f00d88a6f0c02b000782e226d964619d40f80403078298501082605b047096c3f05a600f9d468d86ae43c12eb1cb7b14ca32aa4a866391e6104a6c0ec0a01e269082205609006008302bbdcce1362781c029ea126046131e9b1d8e6092341171bc05ce706,
0x1444dd8311b45c116fdb0f17745df4f576eb9afa080acc4513c3fc9f46,
0x20038b7a008f7000183f2ec1b61f6738c3043e55d0bc22e08b7e4480d14220210123ae7028abd5888a4f49c4d,
0xe8d97261f5e260792c3616028583995453d011688684141378a244563ec03a7dc9,
0x253794f298794d6c69bd7ee30ec104778f9144f5d4045a21a2240684110108091d73c1378a05157ab11142443f0ac8060593,
0xa18a3914dec814f297b94d6c6988daf6094fe5429517011945a074cefebcf5eb802f2bd762389d42b049735f42b90d112034208a110108091c0fae7826a9604bc5028acc450912788015,
0x1581426e14c706e10586c20050b073048f4c048b68d422291ec32e036300ac0f804158242a3df47a2540624480d0822847508084005c91c0f94073ab9e09aa578a0515988a12203d6,
0x163f440ad8d0b60eeec1cae2bf4f4831dc89b8e92300740f0cd0443a85d25fb9d3ec094a,
0x1f4a2ac89ce742d43e17097e6f1ce80e3ece948,
0x6746325d536fed5c2a9ec9581ec711844590f3a48c000038321b8fd30740f018846088208ea07c2e92fcde4a4280e740a2b301c7d92,
0x1a7aa8521cc74fcb0088102549f73fa8386,
0x2f558ec63b2cbf73aaccda16e264bf47,
0xa192183861a9d0d4201a077348ebd8f4a3c28efe3bc8ee63d68ed6f67d9c3eab8c39728fb5e260792c36100580a7a4f66c54984b9ce85aa54553aeaf65878020ac120596162f49180c04b20be402864371fa60e81e0312241182101a0e0208a11d42021003e17497e6f252247280e75e28145660399,
0x1089eb768d530509601c94cce9bbf842aa809942d05721a2240684110108091c0fc1378a050fe8911162b10,
0x39b575533e45f4103938c2023ce1fb4dcb81401d3da6f629e0de158f68bb921f0083c080653478df1f028084e12d87e0b4c01f3a8d1b0d5cadd8e5bd8a651955254331c8f30825360760500f134841102b048030041815dee6709b13c0e0143b1cc3012c6d24443178ec2b0701140001c7e9bd725d0181302cf5093023098f4de081246822e0f85d25f9bc05c0509,
0x20a2c36f66a6022cb46a230844233a1a0882082007c03f2a5e2a0301c7f4b,
0xa54552112eba83a434118210820801f160a034087dcb,
0x1b398c952274754c1e03108850a52140952038fd1f6046accc,
0x14564a47d7a706a3d63b9bb186697068388660a0698fb7283e380ebcae30b40514c701e0208142573de2a9607b25ec77b6447b7b5cc00d8be110621abd387b55d887158670e06208a21832000da2f06e039223f4deb9c72dec5328caa92a198e47a729516e610ba0f83c01088030781582429b384d89e0700a1d8e66f8f81404209816c13dc1c04a6c16c3f05a600f9d468d86ae4ec0a01e26908018027a84302bba48c03a70e8439b0b2c981184c7a6c248d045c1f0ba4bf36c0b88,
0x28aca41acfdb77a7b129ac708e487997cbe0c49c1f6e583b920a3db6100083c0ac1214c280841302d824789b13c0e0143b1cc38384b61f82d3007cea346c3572760500f1348400c013d424c08c26060571d03f15863130f7e12a36412ba4be92e6f4d8491a08b83e02f3f87d9d74a994808cb,
0x5e0b7501d03108c1080d1bc01ce708,
0x262ebdbef62b8bc0954b03d92f63b1c28d1b01e0ac1200c010605714cdf1f028085d24601e0bdba0001c190dc7e9bdc256074e1d087361658f00e0143b1cc760500f134840181302d823d424c08c263d361246822e0f85d25f9b63f87d89,
0x14a8aa4c25d757b8c04030ec0a01e269082985010826059ea126046131e9bc10248d045c1f0ba4bf36c7f08,
0x143243070c353a1a840340ee691d7b1e947851dfc7791dcc7ad1dadecff4a2a739d0b50b2c2c5e9230074668230420341c03e17497e6f159b9d74ace4111326440392,
0x20038b7a008f7000183f2ec1ce02e08b7f376bcb876850074651fe6f3147aa90bde784bdced878faba359d973dd5e538791a4100596a029043d9af910c1920be300bbb5d6c05517837100a4b08daaf4baeadb138e12d87e088238948110b9735f46d352e0e85719a43415823042034110380822844183e17497e6f0179fd5667dd5]
private def records34 : List Nat := [
0xbd076831fa35080681dcd256cc79db1a27609cef146579a37c63d8ec70878f508ac120e00fc1d03c22411821070104508ea22e2e92fcdb4fb05eabd589f671ae755,
0x2f41da0c7e8d4201a0773495b31e76c689d8273bc5195e1e3d423803f0740f0230420881c04114245c5d27d82f55eac4fb38d9c80413,
0x4f0b6606037005c7177dea57aeda252e0363007e0780c42204005e0503f1fe56603dd7b9c8f4228e,
0xe8c7f9b22e65074502e1373236303cc4b374b443dde1017c20a368dcade526288f75d4c5f0e44be9e04ae86cde7986008ce4608c2f4488b2f749b4d4bdf5733b922389d422148113dca3f0b8743dba6afbd661d387421cd92e61f07802110060f02b04820194d1e26c4f038050ec7337c7c0a02104c0b60838384b61f82d3007cea346c3572760500f1348400c013d424c08c263d361815c1658491a08b83e17497e6d87,
0xbcce221e011378564589515410fc30d3444a23a8f3e83a15c8682101a0883082007c2dd04de8aa510008d0201f6a27d93,
0xb8c34f1eb2f79a85a2055068398775bc583498a284e0a1a6f9404069ee55081a8749794ec4385469a8f3b50cac1a62a6338fa570bf31c701a56a1310f4464a723c45094a690a61394a92d2dcc21753e0340410c190006d0c07d10868dac024f9783701c9112c8c16de93706252c1c887264c07c1e008440ac12749181c51900c489046084068380823a8759210c24c64042007c2e86dd3,
0x4c9f3294c9732b4851324c8573234adb321d8b51124bc307e7b81a0c1572175b0d6444861217c7024e5d79114493f114db11b99b0fbe9174be3eeacc9916e368d448,
0x6b6b62d0ec08a9219c1d03c084110ba18a71ad408,
0x13264383327cc9d3632e82,
0x4c870ddc37d3234c8b3244c9332b4ca57bec3890e3438b6c35ef7d92ce7ba9c34ad4821f2ae846d7724471110a42207815824018020c0ae8f1362781c02876398701809627085f0920c5170540812f8c11f76a2808a,
0x2ac3b0702c36452605d3c02e044f7ebdf2984a54001185501c873aea4e008060ac1214c28084e12d87e0b4c01f3a8d1b0d5c9d81403c4d210030041815d452cc9d0d4201a077348811858b1804c0b6081658201e3d424c08c263d36bc1e4160491a08b8ba4be4307dc7,
0x1b63b0adb8a63f7d2e92300740f0221743185bc6,
0x2f76f18463256f44df5733b93d9798f70bd7311288f3e8183c0ac120806530a02104c0b6091e26c4f038050ec730e0e12d87e0b4c01f3a8d1b0d5c9d81403c4d21003004f5093023098f4d860570491a08b8ba1b69c86f27d9f62dcd44b,
0x2463df2481be06f80bdfe0a160be25b635080681dcd21f465c874e8119a9a68e99626798742f788736f7a858a165c603e0201e008060f00e0143b1cc2b04820194cdf4bc7c0a02104c0b609ee0e025360b61f82d3007cea346c3572760500f1348400c013d424c08c263d361815c1246822e0f85d05,
0x26a19a8e69ed7069bc646989f46959a9a68e81820194c2808477a7b4e60e52f85,
0x1931dc96e54440d822300ac8b12a050aa081cf769a102687ca762ea560e05308a50a18001645118675004030ec0a01e269081e01c028763985609006008302b8a614042098167a84981184c7a6f047096c3f0248d020c1f1e614077ce708,
0x53097b352a050aa586dd757785b8346cd2b34c4d3734f5d8350d58351ce0ae08a8c832000fa1b80e460fd37c25f07fd1ca690ee340401a93a598d214c0a6fd99a33f9b1cb7b14ca32aa4a866391e969842e868179027c147c0f0042200c15824100ca6ce1362781c02876399be3e0501082605b04f704a6c16c3f05a600f9d468d86ae4ec0a01e26908018027a84981184c7a6c302b8248d045c1f04,
0x2ec2c36ac028703d9a45064000dc0713886823044104100febcc77c7dc9,
0x9dce51a1fa08018ebcea4620497fb47af63b70b22c14c4cc0e81e19a088750201f697eef49,
0x4fd36180e97ef2c2,
0x47c71f350c10c353a1da46aa68409b0d0370ee0d9a42e0d37a90d3d7596fe1f4cd43aea1c1ffcd477c8d31670813ae0a8d820d2b62109d206e327d1c615207ab346c860c905f180fa7a2ce269cbc1b8805259183698c99312ef6a5da217724ea110a408848b123dcc2c01408210761583808a001f11531427c3c7c0f078100e3c6f9c2202e5a9527234871cb7b14ca32aa4a866391e6104a6c088f73384d89e0700a1d8e67c35309f25e3e0ba06808210b63f810318e27c2d6c3f05a600f9d468d86ae4ec0a01e26908298501085609006008302b80c09816c10047a84981184c7a6c248d045d2fc4,
0x17be48c79f5a3d0740f0210441847d8c51742dce74a,
0xc98d10bb92750885202811040e7bc21e53b0ac1c0a6114a1000b230cea3e2af80a042f7cdb32cc9d0d4201a077348f83be26f8693324c9931a4c4dbd8a651955254331c8f1a42984b4c21753e0344be8104ae908635905b1c44a79fcf85ad87e3842d300251f3ad5c8e0d87b84b98f8082346c07802110061d81403c4d2102b048030041815c534bc7c0a02104c0b3d424c08c263d37820491a08b83,
0x151a2ef5850ff204a6023413fca850e67e02fd10931dd56884ea110a405022ea02073dd0f3843ca010881582498950209d4591b65609a1ba8e022800618ec0743101e0312243680d22f738100febcc78af08e,
0x58d5d105e63cf1e346f0c6e1ca6912ed3ba66341a1b100cb93e86a32bd184ba67e02fd101f03c7a846a03f0743101e0460881c0410d23a88bc1387c36c30d0,
0x7f47875ca6900c100c423bc8be7dcd43686506,
0xbcdef808d40e81e0420888bc6138d2e86309,
0x1346db863cdf1d690ee340407c7f44635502030403299be3e050108fa4608c4381d03c3347782104445e1f0db0c20585d8c,
0x17888a979d5a3b100d03b9cac331e179f212310e2fe0e81e19a3bc1082222f08009c3e1b61840b0e,
0x502179f1f68ec40340ee23157f240c8a9991e23115a7c8de1b783432972747755f1ba58fe2d8840227c1f0100f0047a840c100ca66fa5e3e050109b61a80fc1d0c40787782101a08834917b9c08009ce,
0x1240de2231f017c7c1e0420888bc6103a3185d08,
0x558760e07c648a001860743101e0312243682301a45ee70203c23faf30e,
0x16344c4569f210f05e1a0fea58b621008068bf9c50740f0189de0841111784005e308c,
0x2773486831e6201a3635370ba7b246461f48723005fa20f95e88c6ad2c7f16c42204043c362f0342e0d17e1743e020061a346c078061d83c038050ec730ac1200c01060570806534c4a81041403c4d210df1f0280841302cf5093023098f4de08f8bb6c1246839c080f345,
0x14a8aa8b1a6863ca38958318ac381f29229f2d531424c1f2503b40c3468d8030ec1e01c028763985609006008302b8a61404209816c1262540820a01e7a84981184c7a6c9a421f177514459000618248d07381004,
0x27dbc98b7028f2783410045e04237bdf3dc2080080604c0b608760500f134840f00e0143b1cc2b04803004f509301815cb2000c3725b44448d1b023098f4dbe5e1246839c0f80385,
0x9dcabf9a132080622b4f93be428152c5b1080e81e19a3bc1082222f0f809cde07e1845d8d,
0x7647888a97f1178c2304da44,
0xbc4ad120687118d1dbe6b452cc9d0d4201a0773958663c2f3e66f8dd2c5b3c36423c0042f13e1e498058a1028a6161e52f8879f518e06c603e620768f80801868d1b01e008061d83c0ac1200c01060570806534c4a81041403c4d2119c26c4f038050ec7337d2f1f0280841302cf5093023098f4de08f8bac85c200f97ab0701140030c1246839c7981f05,
0xa9d7b30bcb32049d3e4e3517f0740f02104445e83a444a9184630b,
0x1350cd3d351cd37ae0d318c8d2b3e8d1b461b83100c100ca66fa5a068d219f25e3e050108ef1c70e46d44,
0x1351cd43ae0d3d8c8d373e8d31460d2b569e1f991f3bfd1f07729a403040329a5a068d219f25e3e050108ef22f38e6504,
0x494724f493702cc0ad02dc0b57ce440340ee7cf432972746c3db11932fab99e4fc7014ea02043ce10f294c509309f008210b63f9f37761583808a1f010468d80f004030ec0a01e269081e05609006008302b8a6ce1362781c0287639a5e3e05010826059ea126046131e9bc11f1759222001867cbc248d0738f304,
0x980e7386c041543f0357e174f9f970803e5ea2020f4d8491a0e703,
0x268db70c79be3ad21dc6808035688ba7b1aa8101820194cdf1f0280847f52c7d230880c8334778210441a48bdc69b81865d8b,
0x2dc3c3e68d9a566989a6e69efe86a1b94d21a8e7757068464204b4d1d8d02f3e867d1a42fe230f8dcfc880f8061a346c078f509300608065337c7c0a0211fd4b0d407e320ef04208834917b8d37030cb,
0x16e1e1f346cd2b34c4d3734f4d43351eb88c8fa460fd37c1cd21c7bf4c31ca6900c100ca66f8f8140423bc8bdcecf63026506,
0x13b9a4340f97100fd3d11f277c858d54081d03c3347782104445ee743e1b61845d8c,
0x68a599f354e9a3b1a840340ee7d1e5a1a05e7d25f45a58fe1f11a3603c7a8498231a3d1a80fc641de0841106922f73a6e0a,
0x19f9f357f06922f304da44,
0x17c9d74f4085e68edf4da29664e86a100d03b9f3d020842d9f4b231a3d7d05f1798950158823b0240a0260181e0583c009ea1468d8260460407c131e9b03b49a420302bb040923402,
0xbc4ad12068722f184e1c3,
0x5c43183baa8902f7d3c24a2f05ae744,
0x984660108e124f0cbc42020181302d821d81403c4d2103c038053d3a293e9e3b1cc125179b438d354c02047380f89,
0x1786d57f49008178101f1f557d4de0dc78d21c31f077c75f3d729a43b8d01006a4034323ebf29727435348a967f66424149c678c456a5a0f0040302605b041e01c028763985609006008302b88addcaee54082233f2c87a04231f519e0ec0a01e7a74527d3c9a42024a2f1840b44,
0xd14f9aacc968a74760500f134840ac1200c013d3a293e9e1815c463ea2125178c204e6285,
0x268db70c79be3a0608065337c7c0a02134877917cfb3293505,
0x25b52c4231aa040bc080f8f48bbcbd61d81403c4d2103c038050ec7306433e4bc7c0a02104c0b3d3a293e9f8204945e601ce02204e811d68729926d4b,
0x25b1fc4231aa040bc080f8faa8726faee88fadb48771a0200d4fac900f06cf9ef260102840a298d3bce9e5498879ac8b7078021d83c038050ec7314d2f1f0280841302d826e1d41f48c064372b0701140001c5d775a770c779efd2835c3012cfabba02b048030041815d7b6e5772a0410500f3d3a29134843e9e125178c2300e705,
0x102084040b67454fe4a98d54905e73b43933fc4ef22f3007ddd2822420719024c99a66d0c,
0x4b6a5884635408178101f1d154a9de5eb1f6137b447d6da43b8d01006a7d6530b9f2bc4c0f2586c200b0142c1ccaa0802aa9e75d74a7d7c3210f0043b0a6978f8140423e918761583808a0000e2e80c09816c11eeeeb4ee18ef3dfa506b860259f577405609006008302baf6dcaee540820a01e7a7452269087d3c24a2f1846004,
0x1340ee101ca1ab0c7d671e0f1e9d149f4f7d8c24a2f18409c4,
0x828a15840023dda770c779efd2835c3012ce80ac1200c01060575edb95dca81041403cf4e8a44d210fa784905808c3,
0x2583980a550b0dd3da52c8a1299083ece983ecbdd3dda770cec1de6ac6fc704a04535c000c00712cfab974e8008060ac1200c010605714c280841302d825edb95dca81041403cf4e8a44d210fa784945e3083]
private def records35 : List Nat := [
0x77e3bce50e19aed38607b8969f9107405609006008302ba62bdb72bb95020828079e9d1489a421f4f09230c2,
0xd0d4931d9523d940958a361ee3ed2fb5dbdb95dca80ac411d8121101400c0f004f4eb08293e9e18134572101241,
0x7764f6546400e6040b41201985b069fe8a27a2e15c1f2da52612bbcb0d2d6e006e1be3e05010855b7eae81c04a6c1a845c47a32a508a07d812b9d08c778a,
0x776519cb53bddb936384887e85245c110fb39d0850ce1e9c605e448a,
0x1710a064a43a708ca1693c54e1fb28b92a0806c0b05822056091440956222a9a84307d81791215ce715903c0640d9d784046e0e8e,
0x250074e233eaf2fc4c5ea97b22017be6817ca77180a88f97f6d3fa8ba2608c92130100d8160a43f032a2c691cb0b82419102b0481f07926000c315a256595c656efc089ba64f116a8063503090c1f605e44a4303104b1d5ce03c4e26d0ef07e0800ed1,
0x521b2310cb240c8d3649d023690ee3402c51002cb8c226408ef7179460407c7dcd8e57dd468220560903e0f1a073cae4c2b44acb49a4ae32b77e044df546434f511c13278880c918aa511a845c860fb02f225218188258eae70da1de75e100e,
0x50e3ec86974a869f1445a79dd9f772a95c031fa0806c0b0581f9449124c00186269d172187787d81791290c0c412c75368778c,
0x10705a823046c2,
0x2816b509402322e4bc1605,
0x140a5a85645597114103e1606,
0x523b6a017423101075590427388b82201e05a160c,
0x4eed6a02322e0b09004,
0x148d5a8296ac8a010807a1606,
0x27d7b505596d81f282b485,
0xa4ead40ae50811152822520a087,
0x142cda81052a4a70229285046,
0x1473da874a938f01c501c1f0daa5903a160a,
0x118d5a8528a5c2,
0x10465a81c038c2,
0x52556a06e38d1b638c4,
0x2902b50908220561b898c728e604e1189,
0x291eb500fa3a39c0fc4f85,
0x14bc5a88e82081107e0281006,
0x14a05a84c69388b0462121606,
0x109a5a82a054c2,
0x2954b500f0ba03a3305bc5,
0xa022d42634a8161170462fe0f87,
0x2951b50661a803c04e5fc5,
0x50bd6a017cd671a2002004207c0ee7d99a998d40c,
0xa1d2d438d04e0f1ae040330d407,
0x1311da893b2682,
0x14bcda8028088202b20b01506,
0x11beda85acb642,
0x115bda84a49542,
0x12dd5a88a915c2,
0x123b5a86f8dfc2,
0x51036a254c94270848410228ec80c8,
0x9e92d402f07cac9e10220628b81d3c701c050b,
0x4f856a1590220880bc8f22e0840f48,
0x4f0f6a1590220b0b104,
0x28ebb50b49738225881605,
0x27e1b507792725938e1605,
0x2870b50088220ae116a085,
0x50df6a056022116a084,
0x27c4b5020a548229292185,
0x291fb5009c1e040330d405,
0x52d56a01e03a89d0aa329de04e7148,
0x4f0d6a0110204e0a084,
0x330350939318464801605,
0x149eda808878232c4089d0f86,
0x52796a0ef46589d0f84,
0x2930b507723284689d0f85,
0x521b6a0cc37671ad984,
0x1430da80785fdc199804ed406,
0x9f9ad4198706de83,
0x29a9b5026010082408088a047501e0b49,
0x14d75a8424208114744064e06,
0x150eda804c778160c205c6606,
0x54c56a1ae0406ece341f17704e6608,
0x1615da83ece74da0c2330d986,
0x14fada807c110cd0402f8d406,
0x53c76a0fb02f0fc2b8110448ea5300a08204003cc,
0x14f3da80440f0070204e00306]
private def records36 : List Nat := [
0x14f6da8040a40410980fc050112a57bc9d8a,
0x2a17b500bc2324e08498d1703c0820e89,
0x160ada808c112141e01906e86,
0xa6b6d4027078038110ac12e9c07,
0x29dab500381383c0f8260fb0978ea30811082158228d,
0xa752d40e408298d1824e0b03247,
0xa8cad41c607877a3284036b0d07,
0x29d8b502603e21827c7dc101b402ef909,
0x29d6b5039131a4e0b03445,
0x150dda80620994da0c1847d84149f81283ca,
0x29f8b504e10180e062eacef03b0441f817ab20340b4d,
0xadf2d43c493f2603,
0x2adbb503805608204a1f83e1f60791d41100e19209cd,
0x59e76a018a4b5a20720481f92727cda9d25ba050200442784cd0,
0xb342d41c5334780200589c6938680276b80edbb25971b368f,
0x2ccbb50540410222665045,
0xb3dad415604407c414a99285047,
0x2cf7b507822746503e71c5,
0x1683da80888b8730420b036c6,
0x16855a88ea4c8aa2043eca94410ac01e09ca,
0x5a1d6a01f8c308c0c41d1b40f809c8,
0x168ada83c08b9ce1c741c1606,
0x2d21b500f1cea033687d90921801c9c09,
0x5a596a0ab0820fc4e5d582203a4cc8,
0x2d2eb500f8da1c5334111ce87c1847d8201de04e660d,
0x5a7f6a02204005e668bbc272247da109b407d2fcc,
0x5a896a15924e460104232630880f08f02f034038c,
0x16acda82721000a0440744cd0683104e090a,
0xb56ad411c5a4089602e704e4047,
0x5abb6a0da0c20807402102e2dc6f41e0443312fcc,
0x16b55a871a110200312f80f9ad9324840d81781745c93520237562abd2,
0xb5b6d407e3007781e03a3305bc7,
0x2d70b502090d2120444e0fb8444067f09,
0x5ae36a15d2b2044b488f0442700688,
0x5ae56a0f003c36a7182244e0807108,
0xb5ced40c28ea7d89c08215825c3e02204e044b,
0xb5d6d40220887d8410c292825e5481136b1d4eb0310f84e0f,
0x16bb5a85706f4189405a47591702208aac8a,
0x16bbda8044758414a992871c6,
0x5af76a09f0ae04805c211f67601f0401b5826208e3098408ac55782204e1fd4,
0xb5f6d40441920c41f04271a0889f07f2720703e0243ed2a4410472dc5f13,
0x2d7eb508b82303a2380f85,
0x16c25a807d180201b545c1101283102e1f8a,
0xb67ad40cf0446d0fb39d01c0c40a01220e9c04101f7f2f791703c04f0cd3,
0x2dd3b501051703108a8c85,
0x5b4b6a0cd03c3a40e8b79800f85fc8,
0x5b4d6a0189b4078e75171f608007c8,
0x2da9b50100391dc08d13a329768692f89,
0x16dd5a83ec161ce94b1a0500231083680f4a,
0x16dfda83ec6d1ce82707a4c82207c27c06ca,
0xb706d439d3ec0880f9b404e4f87,
0x5b876a0ab4a98ed2510c01f4064fc8,
0x2ddbb507786e02c38e6605,
0x16f7da8082ac81114004e4706,
0x5beb6a1ce96e04a7d8a01de2fe6608,
0x2df6b5086a54844280550114740fc1009,
0xb646ff2880b1098680bc0408c198a4849130203bee6206ab8100d0290ac12000c308021fd87da1f9834360583490c3bc3ec0bc890ae334e715903c0650a4da0363be108402370801195,
0x113201d11972b4909814856090fb02f224669cf42184e6d0e90403140ecc,
0x96c421fc04341a081e9702e8d4200a902deeca30cc77b85c27054133ef27a8bf40738b00d1102b0481f0780b288d03c989348e057595c656efc089bea85689596993c444d3a2e430ef0fb02f225218188258ea6d0b,
0x1dd94672d4ef7321ea139b0109842140f86f9b8817da079309a7058c2d818c617f154e317dfa0806c0b01a22056091172187787d8179129532908,
0x1eb08046f55c0d028303d607836144546f38b8dd9839401faf704a6c0201b02c1701a1f800619172187780bc2b39c36a1048,
0x54056f85eeb0f81f080692f41418e5570ee0cc5ff71085434026100160f050513a264e4e523bdc511144d460806c0b0681701a15824001861d0a2312063221172187780bc8939c36a8d88,
0xb48bc29dcc729a01a04c2005029489d137ac2999defee094d81102b048a20780b03c8b90c02f224e70daa370629009,
0xde8ffbc07ed809722e9191017898e5ac8c0408c58292b6491300d0a43a1446202c8b81784473c6d4200310780ec9]
private def records37 : List Nat := [
0x4a00e9c43299297f9e4c70bb281645a4aa46739d802a808143d7810422e3d2e069f2100316360670f9faba04bf1b02c1601a148881582451026f7e74263095622096c7e081172183ec0bc894a98fae70da84046e0c4c,
0x264396a8019722582a3d142727e7172b035c0cb0318e85118974094d8034443d862ec0c20030c8b90c3bc3ec0bc894a97386d49,
0xa15d00d42d7300c1e8c02d489517012635502c8988248c230b16e8492b64c30728f1149c9f9c38dbb974094d8097e2c0a4a2000c304defce84c612ac4412d8fc1022e4300bc224a97380c07,
0xed510558da1e04a78e56417c8acf649c1efe821df8100d8161d0a20c24307d817b9c07d1d538c79040f34b,
0x10e8a0329c47f9d99318836ef8201b02c1f8006182558890c1f605e111ce0ae3c07103f47526c4e4c,
0x5b233b0400a3ca150345615c3809d7228201b02c26bc9b70f01e1a4861e102f088f44da031388100be351852f30e,
0x8806844c7739d288fb88d799404a787564195d940e2821c0ea80a9810399f46a6c03a57595c656efc0568f2489b9596d03bfcacfca64f266a8b140b2266ec2f48c0408c288a484ad9244c3f40738e025f8b0340a4443d862ec0c2a2000c36d0137bf3a13184ab1104b63f04020087f61f6c0da4d7936e1f9834360581f0780b40de2b0488b90c3c23ec0bc894a97380ec9,
0x10a034f598e53d2fdc129b01611721805e159ce0e60740f88,
0x2d5e9f92812a85a351d9e504c200504e08182a0681e02c0f2346c05967f16c420c2784110da16e0620e8641bc2e811cb,
0x2fea9188659206469b24e811b48771a0130802744c77ba8cfb9c9902c897e137bf3a13184ab1104b63f040c8687c1e02c082346c08c260a4165858b182042f0f903c83d0378ac121103448c5528899095a67ab8e08b90c1f605e44a54b9c3680e9d7c27842100d,
0x1400b881f436f4350301fef47e55c81ecfe2d88440808178460407c13207981dc1e05a06f643606d001861c0201b02c26bc9b71a01a1487e22056091172187847d817912952e708,
0x17f45b011d0a2310221b589d0f84,
0xa02ec64aacd0189902cc54231e37c61b12906d4b2342829805b385e85a908fd097e2904defce84c612d8fc102177d6100550342e22e4307d8178449526d4a643375e6f0b,
0x180ce2a2f9cff0dbb24e0ac2e139b0890042a7020220835f8c518004c3b42ecc31eb12a26b4802a8700806c0b09b126dc9bd1707e0fcc1a4e4c00038c445c861e21f605e112549b529925219c3d074ebce,
0x55c1520851003c4e4c201b02c26bc9b726f400038c445c861e21f605e112549b529925219c3d31a0e8e,
0xe05bb010288925043c4cfb8990f54102e940c129b1c24d3c0fefd135e4db937a0d0ac1222e430f10fb02f2252a47,
0x940e2074fff9942212da7bfb5e6821df87d40ea6a6bfcb00e9e521e07c9ca97aa5ec97ae5eff7c5f297c660297fa5fb97e25f6de8b12402266ec2f48c0408c288a484ad9244c3f4073840340a42b048a21ea220087f61f687e60d0d816000c3724d03a5dfb424d23830b66215d657195bbf0226faa15a2565a64ecf22e430f08fb02f22521a3a82d87a0ecb,
0x5fd52310cb240c8d3649d023690ee340261004e898ef7519f7369e469f1a5d1f93f95c0b14b681ec2cb8c08440808178101f2079078160f03e032d3930806c0b09af26dc581a01a1f88815824910006180c5681d85b02f47045c861e11f605e4495916e3680da1083284e0e8e,
0x1711fff281af30e8fa328d4d3dfe01d3ca43c0f93952f54bd92f7c94f2f96c83014c0ec8442fedd09559039275c80080560912ef10043fb0fb4c40fcc1a1b02c2b44acb2b8caddf811374c9d9ed509849246256d444307d81791290d1d416b9c06c0c81d84007cebce,
0x16c5e0757708a572fc823d622c8f7617808822c511490928234aeb2b8d2692b77e02b44003d451372b2d864c9d85b678c45692efd506e970c5f0c8c67822456091fa039c700806c0b09af26dc9bd1a01a45c861e21f605e4486,
0x29fa8551340ea13080d8b82c1e3b8060a8452b97e040360584d7936e3490c3c205ef44221b43881001f17c87ceb8d,
0x1099ac103398411aa404d0a7ef412018160087045c08884140226110da03b0fc0f9d5ad2568b9e148166cc0c52,
0x2c939a9a4819f4462b5194089439aae486c12a4849c86a9e346f7809cbeac441999a58795d657195bbf015a230226e565c88373d44993c99aa3fba223a12ab20724eb901049962658c963e5929900738e0100d8bc1e4160b03f4440030c041240d48c4ada89bb0a22fd09823130292c42f2483422e430f08fb02f226e70221b40770f0b,
0x12f7cbd92f94bd530165c317cbfb0c8c67776539581bc4a6c3761445fa130462605245c860fb02f7381101d83206c0c0a,
0x1e01aa16904601fcd1a840c42983d6bcdfbb91094f932c87f74faec8443535043742592781d4127f94060f00282653212b4cf57f43500b6cb0dbd1201825c2df0b95621337617a4602046144524256c9226055b7eae8129b0039c70081783c8581a052510006184010fec3ed0fcc1a1b02c45c861e11f605e44dce0443680eca,
0x5fb5818328833a1b935f4564a97ab13593c0f6253c72b23cc0d8beec844189380806c5e0f20b0e81f944da22232aaa650b4184860fb02f7382b23ac0c4e2054a,
0x6462575fe7f31fb78274f2b6a4e4c1c0201b02c510255888ca0e8a07110f33b0280d01e261fca27058e5bf19050f93930018645c861e11f605ee702203a07d1d4a,
0x13490b743f460ae9f62592fbce93e968946c0b0583a36809bdf9d098c25588825b1f82032aaa650b4b9afa369a974300bdce0581584e40707c5669c4a,
0x9e26fded74fb0c1d725f79d12db531a654bd589ac9e07b0e4c85ace02a5b73f962e38bbf0509b4d4bdf5733f6e31129e1b591e63fba4ae949231d502c897e362f07905874288137bf3a13184ab1104b63f04065554ca1681d140e221e6760501a03c4c3f944e0b1cb7e320a1f27260030c194b904fa2e430f08fb02f7381101d05807c100b,
0x4ff3d19e6ce9ba5634dfeb1c99a3d998219fe918845c7192c201b02c110ea2910c1f61300805203c01c80957ab18269c0c,
0x1ab36a3c3ae1c9a796e950a7990fd3fcc607db4625b3a4fa5a258294da6a5efab99fb7111fdd3005050da522e0f1b4020a3827eaa650ca2d03a281c443ccecf2828bf098727043464158e57e86c5e0f20b0583a026f7e74263095622096c7e0803e0793930018645c861e11f605ee702203a0b00f8a,
0x9f0e5f0bf8a19368616cb85f5de4100d8162346c08c260a47f16c420100803486017b9e07f1d05,
0x17085a7ead387eca2ef314647e5fcd156c4a6c1444e4c00619a79429fbb162441f91702205ee701d0580781f159036064118c,
0xbe022040f62a4156934fc07a8a26e993c99aa41527f16c8d108811b0040bc230203e0990538240307801272704d8e0100d00d0a4a24440030c8b90c3c23ec0bc89b9c0886d09,
0xb7c7c370283a4214102d809b50890f83,
0x5a79429cb57eee4468064c1601a1f94445c088fb02f7386d42c43387b1d4a,
0x1c0b7602051124a0a782a60b1321ea82bc120180281bc321b8c482b5fa0801a511172187847d8179137381108,
0x13cf49c1f3b9847858d129b045cf08178450b09786,
0x3bb396aa320062c5bf574034f51908b8179b587e97c5,
0x10180204bce82d51e129b045cf081791308a9786,
0xb842d3f56c0499d90a1f054a55171e96100b0a26eca33f48b90c02f7389051905874a0e89,
0x583d3bbe44931fdd11145d131d091189882ecaa2295c38012270558018f3d008201b1783c82c26bc9b71605200186f2100314877651858b82e5faba1172187840bc89b9c08a0c48,
0x50a1a87a06b983d18244a89721380a4ac84,
0xc9905fb00fee8b422700f2ab54263a122313045272638dbb905ea082c5c173059800c35d0100d8bc1e4160b02922e430f08fb02f226e707,
0x3140e85c894505b9888f37d3e7172a253608b8fb02f73a0c05,
0x3476b066199a616ac041f22490340bcda87e9a60ec5,
0x96c4252c043412080f87a5c18a6f320e356002038c85d9a0c5758198a0c331005516f65c085cae3f625c289c1513825b7cf4131e7a5b4c50fe8c15e5b0972305b840360584d7936e2c0b80d0780b0b167d2300001c3a1448b90c3c205f13818a5f0586d49,
0x1021b810407c138fb18038ce74da1d23140fc8,
0x2c83e006f6c8b80e44baba386618404124fd09e97064d14b3274353f5e200ad2680abe198935a3316f65c0ab8173f625c29382270545b7cf479e84c5b4c50fe7bfa25b097229ec95de586966300418e3a0007d144072302ad8e025360100d81613622c0d00d3a44d3935e4db8780b4186801dd1bb28c2c5bf48b90c3c23ec0bdce8584be0b09,
0x4cc3091c021757248f4b83246a100d00cc44077f4c262705fd13cf53d91d18492bbcb0d2e2d0273f4cc4832f76519003162dfaba0581a1d210043fb0fac9a726bc9b70fcc1a1b02c0f016830d172187847d817b9d0b097c8,
0x1dd9c891444921d0b8b4600bc221d28500ec6,
0x2810bcf8ab482ad0d0350c23ec0bdce844318108da03a0780b4b,
0xbe2af808d4308fb39d0886302103a0785d09,
0x528937b564d5cccf100108c507e2fd2f86,
0x2c83e006f6c8b80e4506a8bc8141a67d2310688a0a8e4a4661e36613912040d00d514b3274350e85c5c19f000e0fd22e3ec0bdce844318748400423686f4b,
0x258a963678d9d4590ca45205c6282b496d20ac4e0eb70306b964e72190f55a09fa95de586b09b064c00fd0e03403446347a1e418615514b32743522e4307d817b9d088630e90800846d0b,
0x204385e610a0a664a5471e37ac3fca666bcfbab2e02fd0e00d079061bd50578f8b125128b8fb02f73a110dacd32fc1f89,
0xc076dc286c78d9b86c4a497234282b85e047586112ea6612de8e12cf06dac43e3f4100d8160b80d0fc46347a200a81e1d8140680f38cc520c17054130180b4186f5415e190dc6222e4307d817b9d048110239b59a65f8b,
0x2d04d2c7f16c42011811e37290a0b069a48810bd06e9bcc839f5801908c38d05798906cb148305c150d47679413080141382060a81a73105a8b1b0668240303c0b0780141864d3c183048834343f438135e4db937a8b90c3c43ec0bc5,
0x9c4634072ce2d7499497d6f9319304400ab60c45c1f97d5cc1b40462d3f0a6e3640925d41358b069a48810e025f804fb0c04b1b491000073c0bc1e4d029095fae4e33148305c150e85102d13219e86287c0e01460d982a608bf8a190dc62041030d81622e4307d818b9d048631259b55a2b7604c9393e200221d204e4200f83e2965d97,
0x2f3ebfcadc2ac4308fb19a73a6302203e2fc1009,
0x2666eadac2394719861010e17a346c08c862d5071a5122f41c26f0f0bc0915ac83b4c95fa5a28fefe4d1de00d02e4fe38cc520c17135a151862f504c61dc15e79b8190009e7be53b0628cecac151e385efcbf3d8703e92829cfe2914f435c190e8001b4301f437144072444b230620e0100d81613625d2dce84a81e02c0f3d3b03134e4d7936e4dee590f40846347b3c0d54944d4331c8f30906f894d822e430f10fb39d3186d47,
0x5907c00de3eb645c0518c88fd383551c330c2021c1d468d811b72bb950208280d3ca7609bd07a8a5993a7887d818b9d314108da42a2fd0cc0f8cf38cf1ce,
0x4723d9908910c581059a30c4a57660c3b83552e8004ea370c51110a40d97e814600b53a1a0c9f89972f2171f5e4df5c1b19359ea213ff7c440e0008a38158839e00d2e0fc4308ad4016c5a9eafca0e37f3d00d0806c0b0ba5b83e0f016029e9d81bc27489a726bc9b726f48cf89b2c87a04231a3d9e20df61368a5993a1a886703cb312bbc742e2e008394701f1172187887d9ce98c2fc1108]
private def records38 : List Nat := [
0x300b959025844326fc5463c0d1c81dd33feb350abe003244c19cfbebff6450ed01e860091c00e00c141382ac13c1210479eaf42b2510748f82adbf425360bc1e416137a5d3080103c053d3b06fb81f072a2e430f10fb39d3185f87,
0x4ac805c225e0f20b10c1f673a6d13820407880c8,
0xb58b01e930bb788c968a19021ad4fcc9d422149076f90fd040360040f118d1eb09b452cc9d0e1793c0bc1e41622e4307d818b9d314108da0464e11d23e82775c0f0f,
0x10c1ac90185a6addb2a09173c423d250214a907a41c8,
0x241050943ff6968aeded5208fe68ab6253608b87338d314109b40468ed1f413bae478160d,
0xa5a22b2ede1239fa03025079f01078c1de4d6986261dc002628afcf629cfe28652e5e49be8c9acf51007000451c04e0ab174040360584d8974b70040f3d3b06f918d1ec0c4d3935e4db937b13381ec26c1cb452cc9d0d43822e430f10fb39d318f187,
0x446363724311abb96a834d506c9d244088ad6e04823205efc8260a1fcf68ecf37030343cf5d883d60eb1d0b0d2e2cb3161360083968a5993a8986a1c016079e9d7489a726bc9b726f72c87a04231a3d9e20df45c861e21f673a6306,
0x2ff0a48b6407a7e38d3078894d80a88b9e211e71b251bb19804ed725484207c0f4d,
0x9d4523023076bfae771a0f02f0790581d5a183ece75c199804e6d1a82703bc0f0b,
0x30248bcb60f87e41f3078c1f6206805033a4d263d86394771a046b91c2fec91fb0f40846347b3c11a24d3935e4db937af88a7a2586910a8108e85c5a04e194b89bed106233c07000451c0ac3b02a08107b878f4e97506fa2e430f10fb39d0847707,
0x60437e9fc883e576f7fec28208124a0064afdc9d0fcc3fb100426101c4283f455b7ebdc129b0008160783eb0cc4d026b48d72385fd923f61e8108c68f67823449b12cc48854086f21d0b8b409dec7f143297137da20c46780e0008a38158760541020f70f1e9d2ea0df08206269c9af26dc9bd1b02c45c861e21f673a1086,
0x2ff0c092b5218231b0086a34088c1f621490133f26d6f89c7641fe3a110a58697169e8a042813b3c62510f8881c001158f1c18611aeac394d211c2ec1dcfec8a86808107b91fb0f408e911a246134ed1e820a38135e4db937a5d4f01e02cf4ec1be8b90c3c43ece745,
0x13490b77ef6ba7d8604bef3a2598d340f4201b02cb9afa369a974307d89a139040500520980b04215987c01cf7ce,
0x5c0dbad61775524bedfc10806c0b10c0ae088080520980281020987c02422cc,
0xdaca9380fe5bd76d12c20ac80e47b26b3081958cbe844521d4fcc9b526352efc2d193519c1802425f8403608d6ea6d1113c0bc1e4160c4801701b1b8972183ec2b8f039c7761101e827296080a00a4130470f,
0x38a5bd94228b9537264400d083f55ba555f1329d31945a3241d0ec50038e20f0d3135bee3a80030c8b90c3be3ec2b88f1e01cc559ce3bb1001102124b07a09d1,
0xe296f651b9654dc9911ee22e088109258d407a4487,
0x4b832d5e7a2d46282d2c742d14b8b4c0dabdd91c622a5fcfca66a608ad6ca7720c368a5993a185180400440846286a1c86da344a,
0x4b832d5e7a2d46282d2c742d14b8b4c0dabdd91c699a9822a5fc48aff233dc8ad0c368a5993a1853da30080088108c51c86da078a,
0x2c95df5730e11122e3ece71a89b42dcacc7,
0x23838e16380ca0fd6b5c37a8c0373d44089712d40b0ac85,
0x98a2bf4002a7187619185b2e49908982403421637598630848404d8936eb73a01f0040b0157579479e937b491d94331c8f30825361772a0410501a3b0ac1c045000c342025d03cf4ec1be8b90c3c43ec0f45,
0x60a53020510da00b1b02c0810c1f62ac0f00faaf56304e3b494952260100a44e04fd0,
0x7be7f74ac2919c53a9007e5c622e04bf0806c5e0f20b1d4001869d0beb430e704004226d1d24782707c4f8a,
0xd59b51e1d70e4d3cb74a853ccfde9fe6303eda33f324b6747527d2d1288852422f028c23355328651681d140e22eded3218a938935a61898770009836628982abf1822f64016a73f8a19185b2e5e46d498d4bdf573040360584d8936e4deba80030dc96d1112187887da520ae23c559ce0800840f06801f0b0accf,
0x61198144c1b290c155dbcea3045ec8165fc50c8c2d972f212fc6c0b026f7e74263096c25588820430559ce0800881089b0d003e50013bae0811d0e,
0x4be4e2031822204975fb538869bef8c62b0220806c781783c82c184860fb13658aad81390857c2b23aca992880ce,
0x243179008bfb6363c0bc1e41604defce84c612d84aa10194860fb13228009c4c0ac8ea03c9,
0xc23e1940c37674770bfe69ac9c47b18c393fe21117c222710424ba34dc243f0226e993ea908ed54ca1945a074503e4e234f2d3218a938935af00dd6850d2b089befefddffd224236100d8bc1e41613624db937aea000c3725b44443090c3c43ed291710ae23c559ce0800881081e0d003e1611,
0x5a09a5a07b253cb67c06c82110225740817897d0407c25cc0cb7914ec0a0340786a100540f18a4182e0a8260301603140bd1c1173c206211c40044078600e311d75c0e8c,
0x40873ac92b72684182e0a826030168c00c42388003e0ec6,
0xb4134b1fd03d96cf80908810102f0203e0196f22c24e0942476e7cd087c21ab74b4e83fc1f0040579479e937a765dca8104140680f6ccb3274350802a078c54d08305c1504c063b0ac1c045000c342025d02cf4ec1be062c22a05e8e08b90c3c43ecdb45,
0x303da04040bc080f8065bc8b093dbd8a65195393a4400dee0e0253600104c0602c760501a03c8b9e146006211c40044496318b71b4300474d,
0xc24667bb6529158c2430f10fb4a49ecb885711e2ace70400440846286a03c0b12f93,
0x17a9c1d48953f52bbdabd84b5a79f8ba6648760707869a8c26b66a1bad0a33a1137eec300482026c49b726f5d400186910612187887da524f65c51805711e2ace7040044084628e80d4078d455916e3684718,
0x1c5328b7b2af988884ac0684bcc4569e89240d0e2320487b2c3cde1290316115d9966bb93a542920a86a208ec098400a00c150343cf7ca761583808a001868406866380a078160f0020f91e7a76787f9d09696e610ba837fdc129b002f47026f5172187887d84,
0x172e422dd85c4607de429fd46e0bc6,
0xc24b093b4661e393a130180b00c01094d87b84d693624dba2e7842002203c0624763004704e07cb,
0x1b7a135c50c31ca0c3bcaa001a49d83146865617e638e05391e229fe5b9842ea133518883d34067ebdc129b026f400038321b89c009173c43ef252428421001101e1fd062474c,
0x14a24de17990740b007c0764a29664e86a9f610840044078632661800745bca,
0xed4982d58ff49e07b261e6568c6d245b02bd252088113c0bc398ef63f8b0365d5e1e4100643713836058860fb83c04e038089323682b09,
0x17b3d3bd8355626d905f20149c3ee1084018a0fc07d5993207c5b8da0a01225f8e,
0x143047ad1dadecf7bdd42d4085e84f4f68919a6605c7869305180e7054f5a01f1da69b9c45c0a00ea13b0000e4e86a3a8a4089e05e1cc77b1fc581b2eaf0f2080321b89c1b02c25cc97d2576c8254494d6da13126b49b126dc9bd45c861e20421001101e0ae78ea3cc602763a07cc00c8566038089322dc6d16,
0x20038b7a008f7000183f2ec1ed42e08b7f563fd2781ec9879941d140e2390709fc272d87d35365f57375c6e18102ab4f21b08c867c24ed19970866c1ab421b087a00b52bd275314e5c8885220c3e6999a1105c186a97ef00543518621308061d8182a1e6f0008fa6ec6590e18a23ffab10f338bf102670408c429c40d9153c3fd394b4b710165d0e025faf1a31f48c118871b49120be4028000710c5e07c1e02c05359218214fde8c04b3ed772a041401e09426ee63bd8bb3f8a10064371383640d975787905909883c8b90c3c40842002203c0620b89,
0x8f463ce8f4e3cba1923c88f5a66cbd9e67099be9ab99ce6f36c82f900a4e061a183a747dc21080028acd8418a2dc4c81f01a369348d,
0x7b81a0d389055c84b644485f71ce143040087075ea4fd4aef6b3d2c5329d2bd99a981c1d791144787b986a6c3efa45c860fb8421001101e18038c0506407e78e0595998c3a05b8991b40352fd6,
0xa042f285b06abdee3522e7847dc210803003203f3c7566630b71323692f8f,
0xed4982d58ff49e07b0e4c8147af31fe665074503890a2c28e4dee8c6d2441f1d00d0196062817a381383b02bd2224881504c0602c604273ab199a23688e275148340a22200a9cc28d099bf41e1f48c535361b81b1708075cd3cb972110b8d648603f4282853f7a09426ee63bd8bb3f8a190dc3640c100c04b138fb65d098d78790588b90c3c40842002203c0626d09,
0x400716f4011ee000307e5d83da85c116feac7fa4f03d872640a3d798ff33283a281c4720e1496c3e9a9b0dc302fab983609a44eb8b8d800c69e50057a40cbe61cb9110a414454608a1331f85c3a2141429ac97ef43004a1370583e7eb467d860258da4897603140bd1c1cc77b1fc581b2eaf0f2080321b89c1b02c84c517218788108400440780c48,
0x2288c2669c9bd3b0a5b98efd000072ecf63f8b0365d5e1e410064371390988d81622e430f10210800880f07,
0x2d5eb91216deb0d7984c234818239d1c16ff3023c998200bfca172824710c46107f6b10f87a698c1b0101f99fe22f0b1b0998fc0d0b8343f4381f48c0e8511381e02de723c25360e5c9244ada488b8411f73a9214210444bc4e51b8400760bcd,
0x14198a0ba10f0a86a09840849c0c150f377632c5621e3820422a787fa5a2ea14f1c08c438000389c0f016f391e129b045c209e21f73a9214210800889789ca370800ece,
0x47911e5c2dd1e742e50b8c7a35887a743050c91e247ad0c1d9c8423101b00701f5fc0f80a01a636bf0c,
0xac4d8badcef7bbd9f0a9ec8d00f8ed338850074653ff2e26dfd527fd5d0c45c216e1b09835b84163b4a18a867db82340478c08b7087c21a032bda7108bf3431545421663158830f9ab35dc1105c186a74a8135af00543510461884c2005061d8182a06879bc0023e9bb19618a23ffab10f2fc4099c10229c40d9153c3fd2d2dc405974382f04d8936e4deb6cfb1f48c0c04b1188720be40280007365411b08d1b89707c1e02c0f0154950cc70312e5cad87e41e20179c8f200774094d8429abb3f8b0365d5e1e410064371390988d81622e430f10210800880b87,
0x14c85acf2b4cf57f435075e44511847dd599323690a46,
0xac4d8badce42fd30d86a57a130180b0d4200a81e0c29f61101884007c1f0239b42dc0dcb,
0x11dfc7851de47a51dcd0c90b147ad8c1ecf4096e717962809e1590e74847226157d91a0699c42803a32a8a7fe5660c1dc4dbf830d4eaba1a90b70984034820b1da40c151fbd2ab18116ea480f4124a95ed38845f2e04c3d36fab99309318ac0d8461635fb984cc7e1481a3a06885561515b0fc06260f10583c0083ea1bce63887f144d1e370d821e652400d2e468871141614d7ebdcba070129b06d9f60facfa460602588c43905f20140003874289767f1606cbabc3c8200c86e2721311b02c45c861e20421001106,
0xa006e638b1b099974a3115cc1c0091382ac00c79e804fd5d00001c4e0482b22e7847de42c7d08a0c47,
0x88c4c098292726eb8bd3a0001c4e22e3ee0c03,
0x5cb9089fed4c251a4a8d826055b129b0171171f790a108233a505e3208,
0x1853d003144602b731d2a0896a7455a374304c11a1611485c2e8aa22826570e00a89c15602ef2866856ee812fd7826bc9b70fac0003816857615f7b1767f1606cbabc3c8200c86e2706c0b213126f5172187881084,
0x5abd7f94b0d63dd6248045e02111f8315242492a5a9d154304c0806c321fd174b2eaf0f20b0742889c1a05c184860fb99a088778e31946cae9417cd30fc338e,
0xb57a433bfde7a7b85e4219626578109ce821014ba2a8d2546c1302342cb0f11fa97ebfb26f688290b83411c2c79bfbe46bb484d6954f51c8770662ae3fa3029bfaa68068130801409d131d90b1c2ba0f02c1e42bef62ecfe28643a000461f4e91a36468c0c371440721c8c65c4e42624d793624db937a0828e0100d95e1e41622e430f103,
0x615740950b5a6a2a3fa6c739c262d82cb370c081540c211020d8f4d858408178b86b7c101f20434015672e5dbf5182284cfc84c251a4a8d8261fa1c016857c680687e45c088fb827408e95d6c8505e320a]
private def records39 : List Nat := [
0x294429e411d8288a2e1047dcea48505e1001da5e272368b,
0x60276c36fab9885f64a5fe51582422006049fcd0d02885adc42803a329ff90b6f5811a44730b7e8e11e42e533286405c62709623098e0d85a1780816351e371b214452424887dc610034ba824a95ed389cc74c24c62b02276fd6a5590c1304685a4ff11f852068e81a058156fdcba070129b00fac3e0083c07a15f2310e781305e0aa203de586e1675d9ec7f1606cbabc3c8200c86e2706c0b1172183ee0bc4,
0x961ad5ee04900a7be88f9904428107f89dcfe8bfc30299a02f04c20267a2744c08081f62601ea2301da0868223243f26073820a7d2304621c3a1444e13049248308411f704edda7244e3347807320474b3c41d84408036d1,
0xc21ec5424e830cc170543504c201e6e060a81e02c30818cf68c0dd41d84408411c9,
0x500d84346a100663402e0f24ee0a9f8d728265cb0c7efd2bfc7808178460407c131aa4139885c78016a8c9a8ce0c01201a10bbb950233e92208ec156ee81c0020f01626092491b2a091703104f195d2cf68c09352cb750760383e03d0883690,
0x88c086a18088ad52442defc9c2e60828e01e02c0f42be4621c3a1446a3d71191f48c1384c22e1047dc13b769c9139023a59ed18126a596ea0ec0707c07a1113,
0xf002d355460993508c8219cffdf30180241a00c14048410ac9442ead95045f0b6910129a4a792a25f3d91e60ab774094d836c0103d0af9308b8411f704edda7244e408e963ecf68c09352cb75076e891,
0x162a10f418660b900d0a86a098404a04234082140ee7e4cf872a4897b0c233c11180df1e4cf410d451408178460407c1315676fc224c26177490922601051c08d1346dd20f01607a15f781305e0aa203de586e1677b1fc581b2eaf0f2080321b86c0b1fea1857f6391e6104a6c0d47ae232968fa4632c87a049e216d2310e271172183ee0ec4,
0x66a33a8c0c05a019b26ade8245c09c8f04220e0f46,
0xc2ae812b4134d52c7f4d85b0597d71b84220502ab4f21b0102f219f6e3467087cd0c520c3305c150d41308079b8182a3f9aa345c287b002d51935214673f7a180242ad8e0253601e02c050c04b1385c201e442f67e2d80142befd22e0447dc13ad29ed181ba83a0825fce2842088470f,
0x22d300d5c9f3a0322e23c0e8211070784747,
0xc2fb021c2ffe442f67e255a080f8b62ace5cbb7e1126129542f39643d024f0ff4b50b6aecfe2900553c0191180140cfb7bc980dc8742bf972c364e3f4100d95e2f0790590b3a2e4307dc3,
0x2d5ea04ad04d2c7f16c7e4bdf2f80859642204040bd6e346648ac21e4889e6e47f8f808255a47a8d4200a81e250410501a03c333153420c17054130180b3d423081d02707e0f023c609ecdd49,
0x2d5ebdf2f80a6ae9fac15e811aaa5c98bd3c3477020d43305c3081d17f0840f0c61d00891827b38a6d0e34d,
0x1b70cf702122b3f24e2842314200e54f62e92f88,
0x204383a95fbd43a27ea577971609ce28423c00f0e80448810a09,
0x1179a33408cf7861d22b6af61895c88ab3115a240d0e23218522cc8bb23061e231f2c23361831f0104ab46a100540f128208280d01e19a684182e0a826030167a846103a04e0fc1e0478c13d88,
0x95ea57d95e2580995e583a73a596a7eba217266a9cb50c59646956854130180b250410501a03cf508c207409c1f83c08f1807,
0x48c7be49036af4aef3f25f0170bdc1d408081781a1a1ea7f8b918634660b9280a86a2082610028030540d07c0412ad0f016079ea11840e81383f07811c6,
0x1570aa0020bb59186801cb5069ea7f8b911c0201b02c8607c87eb9845c8601d43d0781182c040853184a,
0x64c7e65fab3a844290201b02c4301602a0407388086,
0x147e4ac4ebc22864eea3808a001867504bf081e05e0f20b010059ea14300e81383f08c1602a040798e70a,
0x12aa0bbbf0ba8655c25b0fc16980143e2e51b98863c7004bc87ea8c9a8ce0c11721807409c1f83c238e708,
0x9f0ff23f8b7f40d5204ae5c31921b3f5660764e73a543f0221047d81d0580a81025482f378e7a3a94c8f4e94f,
0x46a101a097f5c6679f42e81142a09842140f86f83c7575d3fd583cc572fc2574aa8664be1c29b482a5928822a1db8c07296278b65e88482bfac020b93068680806caf1e05e0f20b09731f0104ab43c0580a7a8618f431c8c68f4612183ec0e81383f0781602a04073b180dabd19520bd0,
0x22f63c81618fcfb94f3e9dcfe39a0308fb03a04e5fc1e04073a6609,
0x1749b87f4dbe7a8f872d4507efc4249d0f41e0460b0964201b58ca778a,
0x1a58b6682484eb008b70cf734070071a68628d07418660b82a09a19f3f64d193516b88ca5a866c321d0003e86e2880e461027802191156de05e0f20b09732c8c104ab41615e457315b4567158dc21a84086761975b0fc16980143e2e51b98863c12f21faa326a338301f21811c03c7a851721807409c1f83c2390a48,
0x1a58b6682484eb008408eb4bf9c5084628401c836a718a,
0x13464fd93514d07ae0d018c8cf796a00d06a1a33eb00461c6311023ad2fe714211e031513a328803906d4c,
0x13464fd93514d07ae0d018cb003eb64463223f4d22ba29664e8fb04273a628401b49b13d88,
0x3064834344b50d399ef023c34ac520c3305c1504cfe48e857796b65c5c342350810cec32eb61f82d300287c5ca3731464d467060094302f02f0790584b98f808255a1e02cf50f90fd431e3822e4300e81383f0784707,
0x774ea9948484b40e8a071192908c64c08b5f993a844290222b022747e421f000fe889862da00211abf021c9d0fa7dc129b00806c8605e05e0f20b0100fa18f1c08870856090065b0fc85fe1a94ab4027a851721807409c1f83c3687408,
0x3ba754ca42425a07450388c94846326045afcc9d42214811158113a3f210f8011130d001fcff796c420113e4bc7c0a02104c154356100d90c0bc0bc1e4160201f02c065818a05ec31e38110e10ac1200cb61f90bfc352956804f50a2e4300e81383f0786d07,
0x1140423e026979c9d9f1cb57aa0af86b56c158fc09217f01a1a9f704a6c0b234ab402059ea145c8601d02707e0f06,
0x8383c0edf6324895c012a406d00c9704b7d484b4dfc4b2d75010be4c64c10fccbf5622044562176e73955152b9011f18b03ed4b3705b37c421f1d601028432afdf88406040363c0bc1e41612e6080145d0a4941041413524022208683cf508243012c0001c190dc6224e4307d81d02707e4049c8541a21012c91c36a778f,
0x15c8b3f718b45628b4b418662d442e8282a09a1b12d5cb839ea281d0a23112ad059fe148b354515282082826a48044410d079ea149c860fb03a04e0fc809390a8344202592386d4e,
0x18b2184a8e22a8c62b3de08942864d645110c3c10748102a0400b0e708,
0x4b452d2c662d442e828224448967404,
0x345309ab325a29d250410504d490088821a46347a308fb027084398689b473a6289,
0x22f30b38f7e986394d21dc680803543722018840604c15436e7f16c1ce90804257e5ab97073d4503a167e5c5966300436b0d9824034216941041413524524088966a075bfc2bfd0c086a28a292d8c708c7e3848f1b86c3650bda0069723541435e0f02c1e004956bd42080f8260ab7740e025360a64210b3840364302f02f0790588b90c03a04e0fc5,
0x16e0522568edfe23184d838e0d9801a3d1c2181898660b82aa29664e86a45c8601f1b4080668c61d2088e74a,
0x21e0a44ad5f8400847402203c8c10a07,
0x13a933b291d583206c8084,
0xc30714586315811438299095a67abfa1a8437eff2ac95320a401550bdfbce12850daac8a2437a941041544c1404c2003c0b079e723c2c59e97464d4060a81a19d01e8600e582438094d82990842ce100d8f02f0790590dda2e4300e8139b40804707,
0x12a92af7a2c50a18591442b0e2319e083a3f8e704,
0x1480601b320567f442409840018740583c008b0d2d6cb8b6d9e008714e2318613c13ec0e81383e3681008e98d3a67f0c,
0x96c421fc0440369009902b3fa21240a613080030e8cf02c1e00458696b65c5b04db3c000828c23ec09c1f1b4080474c69d38eae74b,
0x105826771dc779561c97e64ea110a408a1c713a2679161c31c14c8421670806c8605e05e0f20b21bb45c8601d0273681006,
0xd694a2ac7510022149ef044a1438ab212c6f041d20407ce705,
0x2f3ebfaf014a358f1b18608cc08b940869dc0889a12404c203f262744c76020a863918d1e8c23ec0e813b9d37c33ccd1e00fc10cb,
0xadeab80db06f0bd5b19f2d1dda10d3b09aff4b54541ae332cce0e85c81274f50550698d4fe781be130810218196060a9e4018b01ec2f6d62c39efd017a46347a1d5a18b51f8b616625ad95de3a1717000e0010780b37b643381e8b8fb03a04e0f9ce9b40821f89,
0x10aa18909a0437f27c885edfa3f16c2cc4b5b2bbc742e2c020591703a04e1061403138a1088,
0x2231b0086a34088bf932404cfc989c7643a6611988e43a20b37b63a10c57796b65c5b81f00218b543960828e10c0918d1ec39b0ddbc0bc1e4a64210b3840360588b90c03a04e6d05,
0xbcfac7b910a2f3fc290e9972657f194b16c420118163d86394771a0723faa46347a308fb02707ce74da99838cdda1ecc90f8100d,
0x810e179848d1986c51c23439e862d50eba177d668840154c79ab8643d468d91a2b0415edc0acdf0487c34803021a281dc198c07a088c0a6211a01a49013080143f262744c76020a38430246347b0e6c376f02f0792990842ce100d8161f48c0041e02c0f27260001c6243aa8b90c03a04e10c5,
0x1333758d591ca392893305e309020220d370bdea82bc611f6074e74da842318110c01c69a60f0c,
0x16826963f8b621008c0a0e35b0fc85ee1db3799074afda3bc01727f1c6628c84186682bc2e4a02a1a882098400a00c1503480f5ac587641e0583c0093931d0003e8a2039183121d5231a3d87361bb780705e0f253210859c201b02c86051721807409c4,
0x17ff46452a3cc5142ad9c7d17e119887a14e432729516e5ab76838c5136824d894a963f91a1414b670bc847e870860564369220c86e218bc3103c13866521c6629060b82a09842140f86f9b8581424c14c8421670806c0b0161a9ea82bd2845c860131b50620f8c60d84186f0a,
0xe590f1e6f02421f3c3fd2d5b80d0d4200a81e250410501a03c309c6831084200e41ca08e71c9,
0x50c1196adca0e3121da09d22963f8d8d68b646a1df2121db0221e1379a3bbb99074a1501a882100281503480f5ac51c048386048c68f5643e9180083c0784e19a687f3007198a4182e0a826108503e1be6e1605093087754c8421670806c0b0164e4c00038c445c8601d1b538a0f86,
0x33c1e8f0210f70f5b047ed6cfecbfaa47091a6f3e863bfa394771a0200d5c53413c652c7f16c1ce918d1e8f8308fb03a6f0095ce9b5334108401c807e6e8d,
0x4127df4066121e172741af7070129b00084e1998a9a1060b82a45c941c68313a471c6,
0x39643c79bc09086cf0ff08c78d9b1292188d0a0ab543b66f266ad1dddcc83a50a80d441080140a81a407ad62820fd0e046347a7d230010780f27260001c623f8b9600e322e3ec0e9ce9b50841b0401c838c710b]
private def records40 : List Nat := [
0x484879408878e1e9879d8a418660ba0a1382a098420583c1413933e0006f80e6e0c41c2181157c8d75808c68f5645093087754c8421670806c0b1172180746d44,
0x99ef0d3fcd2d6cc342cd064a747d9ce9b438c108401d207e6289,
0x11035f6f101c331150d045c7d92845004ae74ed46523c660a,
0xee467b88d0d39b0864b48d2d506ca04b0deddc942a0410501a407ad62c3da0f0d42043de010e85c5c003808021fd87da1f8ac05af8abe1e37b643381eb22849843baa64210b3840360590c0c3d61e0873a7f16c4222e4300e8de0421007487,
0x10f8c3e987c43dd0c346a1021ef008742e2e001c04010fec3ed0fc5602d7c55f0f1bdb219c0f591424c21dd53210859c201b02c86043d70f3c3c10f261eb45c8601d1bc0842006,
0x2fb78188b8fb2508a0095cec6523c7789,
0x28141a62f234b809b0b7a88db91bc67b99f30d3db0863fd2d56cb541b2d1dda10deddc942a0410508e06866407a61358a0443db0f98cd0f385c1504d1343eac26d14b3274350810f783c0b0780137b63a08024317161fdb81f0007db0f5918d1eac8b02845afa602af87e30ee8e0a64210b3840360590c0a2e4300e83,
0x99eee75c34eff4b506cc3020443c334314830cc1705427118d1e8e04943ee350801e0a8941041403c1a22e430749ce8470626d07,
0x14a24de17b56641da3b3337007f35871a1f93e9183f4d7574728e33128308821a8080a04087841e0f0702492487dc4e1998a9a1060b82a231a3d0d05445c860e939d08e0c46,
0x60c37a75171f673a0c04,
0x590737b008315c613866629060b82a470cc30808068920767481798a9f66d46,
0x590737b005c0764c8a1ff3e918a28fd35997574e84e1982e0a85e1a124470cc30808068923ec0ece939d05e6286,
0xbf4bab1f4f3e999b8023018eeb0e31881f587da1fd8802203881bfa3022e51dc1989a0200d5100a3947198610f80407e62f6ec0d0d0fd0e03605849248288c3ee270ccc520c1705446347a1e43f70fec3028b90c1d273a0bc5,
0xc36e59fc08659af908a2c2f6231f8862d8b53fc246b91c2469910afd13092054270040f22e076749c6831330dee2044b07cd40b,
0x58f3346cde0c7570179f62051f0701b02c87de1fb87f61817f648fd87a049e08c68f4331693f4728ee341727198a4182e0a8fa460b572e0e7a8a074288c47fa203139172183a4e74cc1b50fc5f88,
0xbcfa18e91a70311c261d91ae6188c23ece75bd98e9320987,
0x617b3f3c85b20437f859d14ebc8d10fac88330831d0b6ccc2902df79f51c3a82e588162075887c17b1e7822093105fa93134b573144b83ba97e9e8e053a28228321d000681721b8a2039c6311fa1c04bf5e0f253210859c201b02c4921f7103c4e629060b82a00a1fb87f61812e96e7f9fd923f61e81278880c8c68f70cfd1ca3b8d045c860e939d3306d46,
0xc36e59fc08659af908a2c2f6231f8862d8b52e7af3ee3510296aeb10f85c18bd3d63d1411ae3a11c2721716598b716ff1c01105fe986394773fb2683f4381309243ee1509c0103d0fec302ff11fb0f4093c440646347a8b90c1d273a6605,
0x9988e184b808102f5b9f319ee6809a0e7ec9a326a2d706f464c839f580231b22b449248270cd3420c17055b3514b32740ece94f63145bc5,
0xa5126f6acc83999a7d601ac2307ebe447e9ccd4c2eae8e51c24189c333148305c15514b32747d81d9d273a628b73502fc7009,
0x26a2c00f5c3feaffdc64141a027d105802309438c62201b0d3fe4090abe67b915a0343cf6e393a040ab6fd7b84c1242078ccc54d08305c150040f0afec723cc2094d8119f9643d024f046347a27110a45491a6f3ec41e350811068790fecb5101c3ef0c08e08b90c1d273a7145,
0x13464d453f66b8341e323404fac00cf7460fd7f98fd399a9817975788451c330c2884de7d883e8ad99664e86a10220d96a2030f21fd1c048386052487dc4e1998a4182e0a9172183a4e744,
0x5fe54904eeff8183d32551379112c54c9e4cd50ca77f752bd0db58110621484ccdad16ad59564312895887c1185e45150cf49c7e633dcd01341cfd93464d450281e00ab87a7620f8c8d55ba0705e0f2860498492224c080f79425914c8421670806c0b28ea50963885433d0c5cde641c4e1982e0aa989997574721f7d99664e9172183a535a7d9c03153d88,
0xc08486921301ab4deff2a483f0307a89bc88373992a993c99aa258afee994e972e4295e9b8b80ac43e3a121f98bd0ff93afbb0fc0d0d12d442f335306f067ababb20e18bbf4382f07943024c124920a230fb89c3305c15445ef284b2442aa64210b3840360587d2304621c8e22e43074a6b02c3806287,
0x2486c081e12122034defe3a483f0192a89ba58a993ea8653bfba95e889335309720726679b8b808f9062a72ee848bc6f13afbb0d06a9cb4fd0e0bc1e50c0930920a230fba8911261ef284b22990842ce100d81622e430e71c687e31b3dc7,
0xc513d3fc5c1eec5abbfc310291a6442bf428889c3a144feca18e4621c3e0bd8f618e51dc682488b81d9d204f10016031330d409,
0xc36e59fc08659af908a2c2f6231f8862d8b53f40103c8b8649d008409e200318961049,
0x8802d7987f69ee87db012a66b01ab07b220dcf263fba117f7dc90e04909d050cc17055b4444d207e61e19587118c110895a2ac3e0bd8f618e51dc682490fb901ef5284b1bc098284b2442aa64210b3840362f0790588b90c1d28813ec3f031330710b702e0800f0d,
0xa09cc35409700e34c2f774094d822e08409c8f04607c0f47,
0x4d1d63cdabd3555335888470828660b82a0cc5a480d583d9103f30f0c9208bc6e7930aeb2b8caddf81137d50ad12b2d3277f77bee4a22315002355e3213b682b02278044ad1561f05ec7b0c728ee341304921f7203de5096453210859e94258c201b1783c82c88a2158605172183a51027d87e9ec660e23512dc100c,
0x33d17071416aeff443fbb3f44c0a228b81d9d008409e204650621049,
0x10b6ef48895201889cc8c8203560f6441b9e4c7f7422fefb92888e21d2b0220fcc440b7c3c3ad02e50efd565887c17b1ec31ca3b854340400f002355e32886c6a886694470cc2492487dc4e828660b82a258f68889e04c1783c880f794259221553210859c201b02c5cb003e9182310e1d0a245c860e901c0587086,
0x160f4eef9124c7f77be2b022781305096453210859c201b1783c82c45c861ce0450628e81f10826c80ca,
0x34a56875088524457c94446ab518264d42319cffd8600905029080c4143c311383c01250f4ea57ee4e834041851148e846144870ab7ee5d038094d81304943ee20789c333153420c170544b1ed111260407bca12c910aa990842ce100d8162e48b90c1d20380b05,
0x34a56875088523a67568083,
0x3464d47778a42673f0302a8600900d6e393a04004613d3a6648c8e7b974094d81244adc3ee270cd3420c17054a2260a12c910aa990842ce100d81622e4307481683e280aca0eab88461fcb,
0x1338309a806a30243bbc560091702707cac95c0314741148,
0x918f3f9206442b24ebab8d49209c3081d9d26d05b8da03e84309c3f040088630d,
0x52893785e63cf1e3eb56c30d4d333cd1d729a46af4ee0cc5fc7150d010223588cc521ba0704921f77f15a310aeb2b8cadd2b44acb88c7e044df5460f6444c9e181931fdd08bfbe2b02288bd56203de258de04c1425914c8421670806c5e0f20b392da222885622d0f1172183a40701e03e0621008,
0x39565149629435bcc7228a4423c2300cc221902ac087bb2d511b83c017b8253604c0a230fb89de43f4117c98feef7c56044f0261c96d111445eab101ef284b22990842ce4b1840362f07905910aa2e4307480e03c07c0c47,
0x16ab804105a162d801611e82fde9df3871b88e64c7f77be2b02288bd56ba04a6c0963781305e0f2203de5096453210859c201b02ce4b6888a21545c860e901c0780f86,
0x9206c93fa1a8118915c312d1d8d494080411a0141dc4d3952403c1e19ef860222f4ecb56e63c0868a4040bc230203e09911d8e04c1249243ee20789c334d08305c15260a12c910aa990842ce100d8163f8b92b462445a8b90c1d20380f05,
0x1240c8c6c6da3b1a92810082340283b89a72a48c30111c7810d0205e118101f04c260924906103b3a010813b682dc6d0cd0e60800fcc,
0x1231e7f240c8856af522548ad281a88233dc400a212715034888e23f5b0fc85edfe9681e0f002275fce74251e3710034ba23d3115a88b5fcba070129b0260924921f7138660b82a4c3de5096488554c8421670806c0b1172183a40704,
0x50c1196a4b45e7f23090322a4885261241a81d84204e0f873044318d408,
0xa28b08788cff4b4866ecb53f438130288a2e076108401c804e3982218a6da104b,
0x23a39125c5b57ababa38661840436371229166455c487b2514b3274350e04909c3338cc520c170548b81d9d204e0741f0e60886309,
0x22d301460d43c04d485354673f7682060090ac20343cee4e8104618487199118a39ee5d0253604943ee98004117b07b22499f0226e993c303116a8feec45eab101ef284b22990842ce4b1c42a100d8bc1e41622e4307481f0312701fc7,
0x27d2309efab4650bf07e3bc5bc5,
0x19209a0445f95043488118064320555a9fc74aae24b99a98447c40d101c4010fec3f30f0c3bf0ee43b38924ae32b77e02b442e344dcacb58932793354179fdd08bf1eefb0ce49ca888cee0cc45434040891fdc129b00414708604984921f713b688883ed0eadc689058a4182e0a8ac08a22f55880f78963781305096488554c8421670806c5e0f20b0020f01e45c860e903e0621106,
0xd19115cd4290f24673feb1118600906803050121042b25112683c010ab6fd5d0253604c43ee276d111261117aac407bca12c8a64210b3840360584b1c42a8b90c1d207c0c45,
0x116980e020bf6aa4c411fdd162dd091611e229e9df3871b77224f88bd56ba04a6c1783c89887dc96300186203de5096488554c8421670806c0b1172183a40f84,
0x2461206d1d9156459c21a35250201046805077134e54900f078075e18088bd3aff5b98f021a290102f08c080f82644a3120a60a12c910acd0c520c3305c27054382990842ce100d816130492490fba2e4307483,
0x9717000e8dc43eab22c0a116be980abf3e4bcdf1f0280841302c013d3a2901023020260e0a64210b3840360590c09304943ef129a2e4300fc3,
0x25c5c003a3710faac0a116be980abe382990842ce100d81643020137c7c0a02104c0b44a68b90c03173a0985,
0x1c785ec31811728fb1773bce74139be0fc6508,
0x2fe6c8968bcfa234486864086b50e04c03c46347be444471344aa01018fd514b327435080681dd12ca3947198610113e4bc7c0a02112512b84c0b44a69243ef0c08788b90c03173a1045,
0x17fdc74bd0a2d60c43bc718df03c0806d46,
0x14f65fd31d0aef2c34b5b2e2e00897625b888e26100d03ba2594728e330c20227c895c708604924921f78954020f00c978f81404209816894d17218062e744,
0x2670613500d4635728b88f0270844245,
0x1049fcd73f5040615aa148c55b129b045c0f8230422088f06,
0x3440dcff9865d53f6bba44103329018c0065a074503890168d42c00b5c044c6089821607081ba06bb17f74020a0678e10c09301f1c46317c9c3b8e8e198610113e406ac1ec892f1f0280844943ee1178dcf263fbbdf725111ed111158113c1117aac402b80030c0604c0b44a712a92c6bc1e5130a60a12c912fa990842ce100d8160048b90c0310841005,
0x19209a0445f95043488118064320555aa26580d583d9106e7931fdd08bfbee4a223f704a6c01051c09824a1f70081e978f814042da2222b02288bd562015c001860302605a25389549637813050964897d4c8421670806c5e0f20b1172180621084,
0x5201320b0d7f4dabd6bfdbe3e050184118ee1c497e100b71b48cad44a]
private def records41 : List Nat := [
0x48c7f84903234c8852ee0f813998080d406,
0x23a1717134b57a308231dc3892fc2016e6a26d09,
0xa7c7136c4d7125ad42f2198f08d86021a88fb94d20222774906813420051131d9133a3947198610113e260a12c912fcbc7c0a0210181303c0b078382990842ce100d816130492490fbc4a712aa2e4300c43,
0x16005a82ff80931aa7f75040d858b110621f858479e5587f5e9df3871b77226f89561815e0f21b0200b2e8129b045c8602,
0xc17ec04982d39ffc0129ed559060209d906c2c58c4a20fc2c23cf2ac3faeb8bd3be718c238dbb974094d822e07c0c03,
0x14d45bbd253c72b20beec8624e0140107a511b6888e845c0c44139c01caca3a82f046054a,
0xb24f125a23e771a02044c1334ca56a07313abfcab1405b0348102f48dbb352a0d0d0fd0e0010780b2e8be1600a0091398f4ea2880030c6025c6e0dcec1ec88568959657195bbf0226e993b6d116a84912b69222e07c209ce1385651d55d2370760bcb,
0x8ac9a284844180971b80689c2b20a44485,
0x31258bcc93e3c88fc4d786081a2afb94203befa7706622a1a0382488b81f08284309c2c03b4bc1f8201b43b4660d,
0x9152c93c46ababc41e1f487c6186c4c3508113d87ba20087ae1fd87921f68e01e2f8580280244e63d22e07c20a10c270b0728eb04407697a7b07e0806d0f,
0x4c882bf0289f51c330c245c0f84142184e160e51d60880ed2f4f6388100e,
0x3b95ddd42a08799047608c14218ffaad513f8112d3085d44ee491307a5a8c2adbf4253600f2e8be160568959657195bbf0226e993b6d116a81e787e700a828020f40b2f44f03887e8c151214373815139a2e07c209ce1385651d4842ba0b0904b,
0x810b77b9ce95154866b4c7604c140a2206068299bf9b140c02a0900d13c8d42c00b42ad894d80040b03cba2f8580280244e63d3a8a2000c3045e60307b220a57c05d08b81f0827384e15947547a4209,
0x56ef4a808849dce7ea0aa43cd0cd698ec09828030347e6e6a33a0150c012156c4a6c016079745f0b0050041e9d45100061822f300ba7f85845c0c5ce1382124706,
0x1bdb4e065f86e406dd159681b8c24220068a177e941ae7405800974050041ebba182a245c0c5ce1385644246,
0x896a2578976253c4ea2e0f4250b6c8b8188827380395947502a0bc9,
0xc35121e2ecd26be907d589069e07b0e4023fecb81401d16901352225d9c425a98c25784425389177b69dc30dba371efd2835ce845125f068220c4357a70143252761107a680c1f0040f2e8247b9858028020f4250b6db44446025c6e774305448b8188827384e1594750a8100222401c4474d,
0xc4ff2d255144addea56810e73954866b4c7604c140181a07e61e7bf9b00a825145bf22089821607081ba2c581ae821dde28eb542918a4b14195c656efc0568a26e565a64faa0ab625360082819e3802c0f2e8be1600a0083d3a8a236d11000c3045e60307b22450f139a2e07c209ce1385651d47,
0x49880f5ff50d0120a0063b227969869d201a79559a213aa22f110a4088c6388fb7fa055b7e84a6c002079745f0b0050041e9d4258c0061822f3012e372448a1e2739d0329711703e7384e1594749481108,
0x22909ddf021dd1139a2e07c8c9592b82101147,
0x103026807d4ad688646023b2257484b20b6253cfe6d01a40556e7b228f4c462910ca5cbca748a3628760f644156c4a6c002059740500489cc7a51000618c0f212e371fa45c0f84139c270ac86,
0x1a70607b8969c2880341104d2c40ac22c6,
0x3121ed0d381278bb1a6d12b6d735f46d352e1d1690107c0c50739c56608c0a07e4ec2289,
0x3561e1b5375e839010a202222c5,
0x5986685c78a5da25062839ce00e078acc118140fc228a,
0x3123350d331da10d1c3ac7b17914cce0dd7d1114dcdcb81d450088520741116863404710976da096a80a895ef6094e988fd01f028020942db180971b93a5e4194b926219062209ce1385661107,
0x38f0bd864496e542227744bafe39a0130802744c9c6a3947094a25399825798425a81025da4849402a32407a090680e00c1413c12105021af42b25114ec527e425c6e3f4010780b03c052f8580280244e63d3a80030c250b6c8b81f0827384e05,
0x49e0717a1d9a7764b70e9a00b7e2cc2d0ca5c5b87e2ac838414742820886,
0x770c71a77ce17a4d89e070648a856e1f8367e5c1f15641c209ce1390fd1d08,
0x313dbbcaffa8abe4c3efb86407a09394d200c281dc440846806837184c2005036eefc2744c7670d2821e7a735dd45ece83085d3f0e3f0ab6fd094d80041e02c0f2e8be160373f74305452615a256595c656efc089ba64edb445aa454714f828020f437eaf44f03832015139a2e07c209ce07e0465047,
0x20444fe49402b01e82403110371efd2835ce84b4c20040b0c15115a256595c656efc089ba64edb445aa079a36ef0da75eddd498ba0280244e63d22e07c209ce475088100231d603c0b8b,
0x16ebcf04e85bcefb92681c70050041e9b6da2229303a2d2020f9170317384e63a8234040bc8,
0xdaca938078bedc8aca7868c2804ec8375e39043f110745a4041f08f223988d6db0c2062839ce07e8ea08c0a040130244b,
0x1779455f89edf7d80f412019a7be4bbe6f0f08aac0478a9d848aa65ec30f8729a4140ee108d00d0261002813a263b1a620156ad0479400622e0368a97f65c0a05e83a278b407202190700f8020f016079745f0b07500061b6811cc46ba50963930ad12b2cae32b77e044dd3276da22d522a38a7c140107a02a27345c0f84139c0fc08c6,
0xc07a4c00c23110860dc6b50dbb153f0cbd13c0e0ec086b24088f4d246fdf11341a07e72806da705086ab5c315ec76133ae808f2245a71a2e08fa252894e257896a25dc55a307755149915188e60102c0f014ba2f8247b98580280244e63d3a80030c2358942db453e8b81f0827381f85,
0x7861b74561b8c242200d2ca5a24484,
0x930ffac07a090ab6fd094d80688b81f0411c84705,
0x1dfa508ac5aed3860eeaa2931a771582401a2b30a0ec43cdd05b8ba1f8362e1000081e5d17c2c0140122731eb70bdba845c0f9ce13903c1046,
0xb20395ac7b2a4906b8078bb1a6f5db44b384dcb81401d169011c4ae0c4631585506c1148c3f1d1f42dc1934ef2e4e9265f573774f707ca22c80030c235b6c521d4113843f1103141c209ce1390ff2282004408cb1cb,
0x1b5952700f177aeda2511adb6089c21f88818b9c08005011ab30242288,
0x285bd746966d14ac5735317cc86d1111102b0483106c0c40d39c2721008910828003811ab3134258d,
0x1283f88dab18634eaccd120d3c0f61ca2bbbc1379291403d36bfc1b15a97beae60e9a072d392808e2ef95c318ac2a8229187e3a0fdbfa16e0c9a77972740f974511646d80061b68888a43aa2b715824050041e917031104e709c87f9144302011208d1d0c,
0x12b3be08b92171a07da22245ce709ca035640bc6,
0x5d08afdae182a29322bd9437e8ac74e8add74050041e8a43a85609117031104e709c87f91443164040224118c,
0x13d2c92021ab942bfd63b0260a00c0d22c1223dc129b00581e0500489cc7a75000618c23311c8abf70064ef68ad629f45c0f84139c03c4486,
0x4222b10cd8b143d3b218098283f80c0d0b680f484248088054120581e5f0b00500489cc7a751440018645c0f9ce20338a4706,
0x4a4f4de4a532915ba19c0da7735a971880478aeda7b0dbf69bb1c5b170ce0fc283fc4d85a0e89e6c8b40728280864e484bb38bbe12d4c62b04af065c22129f90122c565a22c3090068b14c2330a4470ea8abe29fda04a1889b60f80202974123dcc2c0140122731e91703e104e704,
0x400716f4011ee000307e5d8317045bfb99b0fbe9599321149c44,
0x16099e311cec753ec0b44,
0x29c49097dc258a341994e0abcccd86b222f7b90be3808a373361f7d22e3687dd5996e264d447,
0x8fccce8232665043,
0xc2bf0fea2e73a0c03,
0x939165b9d8ea0b43,
0x5ea14ab41d0270860fc4,
0x5d7175b46803e06030c4,
0x5e9d6fa5ce9f60606d04,
0x2982a7a2e74da1321149c45,
0x2883d0e7d959b512dc0b45,
0x17a852ed0740fc619b404f2f46,
0x18b65bf51867d9ce84405e6d06,
0x18b65c0705ce74da0443ec08c6,
0x16da11145ce71599b46a25b86,
0xb6cf023b9d3680f1170403ec07c7,
0x8f8e858310888bc200c208e5f87]
private def records42 : List Nat := [
0x62d9706cfb01f73a110171b401e2288,
0x2813b0928b9ce8400620f01682f0889049,
0x2063c426d02139c0628bcef4d5408600e303a0340f8d,
0x18a0b913212012c356a430742e2fc489cddd74728e330c20209206a2d713046260527a74b950600ec2,
0x87c1d0ad1460c43,
0x83c140db1ca0c43,
0x8040311d2260c43,
0x8140e1552960c43,
0x8782019931a0c43,
0x82c131df3a60c43,
0x8080a21941e0c43,
0x8948f2604bc9703,
0x90cc42a2540a783,
0x8c0d72e45c4b803,
0xa0be40db36668cc83,
0x9190238a710e183,
0x800453ce798f283,
0x9b4f441081d0303,
0x8e9144628c11783,
0x864a74a69492883,
0x9f5194f89ed3d03,
0x82a233eaaf25c3d83,
0x8cfe0ad8381f2ac03,
0x82ae341ab12603e03,
0xff91798ad0620643,
0x9411798ad0622843,
0xae118e8ad06227c3,
0xb8918e8ad06206c3,
0xcdd18f8ad06226c3,
0xfed18f8ad0622743,
0x6708c8c5683103a22c4,
0x40478c945683103e2644,
0x9d917a8e506210c3,
0x90517a8e50623643,
0xaa11968e506235c3,
0xa511968e50621143,
0xddd1978e50623543,
0xcc51978e506234c3,
0x67e8cd4728311860744,
0x7728ccc728311a207c4,
0x19209a1c83842,
0xbf2208f8461ca3803,
0x1a09b22000f42,
0x15b0fc20c1042,
0x1e41682204342,
0x91117b91d06215c3,
0x84917b91d0624443,
0x8ad1a391d0621143,
0xc6871a391d0624343,
0x41978d2c8e83103e4244,
0x19a8ce23445c2,
0x17ded8bb22c46c2,
0x18d3c3023845c2,
0xc6a20e391d0b04583,
0x93d17c9550625243,
0x8f117c95506206c3,
0xa6d1ab95506251c3,
0xaf51ab9550621143,
0xe711ad9550625143,
0xc791ad95506250c3,
0x6ce8d84aa83103a4cc4,
0x71c8d7caa83103e5044,
0x1648762a85442,
0xbf3a1379550445403]
private def records43 : List Nat := [
0x8d517d99906262c3,
0xc4d17d99906210c3,
0xa751b59990626243,
0x861b1b59990621b43,
0x860f1b79990621bc3,
0xacd1b799906261c3,
0xecd1ba9990626143,
0xd151ba99906260c3,
0x7648de4cc83103a5bc4,
0x7e68ddccc83103e6044,
0x85517e9df0627443,
0x89d17e9df06210c3,
0xc151bf9df0621b43,
0x85d1bf9df06273c3,
0x8cd1c29df0622043,
0xa0d1c29df0627343,
0xb151c49df0627243,
0xcd11c49df06272c3,
0x5c68e2cef83136a0744,
0x6dc8e34ef83103e71c4,
0xae917fa1906206c3,
0x96117fa190628343,
0xaf91caa190622043,
0xb991caa1906282c3,
0xd511cca1906281c3,
0x891f1cca190628243,
0x69e8e6d0c83103a7dc4,
0x448b8e750c83103e8144,
0x115b45734ac94c2,
0xbf5e2baa570b09483,
0x951180a604bc0b03,
0xb61180a604bc8b83,
0xbf1e31d822532a503,
0x979181aa25400b03,
0x8c97181aa25409c03,
0xbf5a3808225b6b583,
0x92d182ae45c40b03,
0xd45182ae45c4ac83,
0x900b183b366680b03,
0x900f183b36668bf03,
0xbf66479b810e0df03,
0xa1d184b8a7100b03,
0x9207184b8a710d403,
0x81d185bce7980b03,
0xb0d185bce798e703,
0xa45186c1081c0b03,
0x952b186c1081cf783,
0xbf625bdc590e11503,
0x945187c628c00b03,
0x9717187c628c10a03,
0xbf52626c9f0452683,
0xcb9188ca69491d03,
0x8dd188ca69480b03,
0xa31189cf89ec0b03,
0x9a9b189cf89ed2f83,
0x4a678c6c568317fafe84,
0x461d8c6c5683151ea304,
0x8a9a371ad159c9283,
0x46e38d148e8315a2b384,
0x8dbf95248496b403,
0x72a8d148e83149092c4,
0x800200888a1120143,
0xd59b50111162383,
0x9ec3909812e0343]
private def records44 : List Nat := [
0x9e03909812e23c3,
0x804e01781412a2283,
0xd4d9b0171162503,
0xd559d08b04a2a03,
0x12d1941522b02,
0x12d2020462b02,
0x815205c8c21820cc3,
0x816a05683206830c3,
0x817a06283c18e3083,
0x818605f8111863183,
0x81be06583a18c3443,
0x9b0230d019e31c3,
0x930230d019e0ec3,
0xfa9c10c302e3303,
0x819a06b84019a0583,
0x819e06b84019a3083,
0x821e0838c304a3803,
0x82060898de1c20903,
0x820a0898de1c23083,
0xb002d10820e14c3,
0xc67e2d10820e0f43,
0xc6a7460272124703,
0x83671aa91d0b04203,
0xcd94d0112664d83,
0xed1c903c26e4c83,
0x9b81b13f2804dc3,
0x9801b13f28003c3,
0x845fdf00e26c5043,
0xd497f0172664f03,
0x843e11384027a4c83,
0xe1412b93304a5403,
0x84aa13194e2a24c83,
0xf49e90112de5c83,
0x140a302e65d82,
0x14082cb0ca5d82,
0x85be16d8172de5e83,
0x85b217086a2f65b83,
0x15882e52f65f82,
0x15882e30d25f82,
0x42e70bb41f17f0d05e84,
0xfe818e96f04a6483,
0x13b9ca3266582,
0x13b9a40e66582,
0xd2dc601136a6e03,
0x1210b63726f02,
0x121039d0ca6f02,
0xd1dac01736a7003,
0x87521d987e3820583,
0x87561d987e3826d03,
0x13083b50d27102,
0x1308cc3827102,
0x43b90efc1f1c53801a04,
0xb7cdc1b504a7603,
0x87d61fd9d63b20903,
0x87da1fd9d63b26d03,
0x1140a61067702,
0x1140f83b27702,
0x4401101c381dd3b02084,
0x88be22d8113ee7e83,
0x88ae23087c3f60403,
0x9581120440603c3,
0x98c112044067ec3,
0x88f623380e3f48143,
0x88d623987e4027d83]
private def records45 : List Nat := [
0x88d223987e4020583,
0x88e22368173ee8003,
0xd79971f704a8503,
0x8942257a1242a7d83,
0x893e257a1242a0903,
0x10b06c1068602,
0x10b0f242a8602,
0x44b512ed0c8224282084,
0x89f22788321ec8bc3,
0x89de27ea2e45a3dc3,
0xbf5e403c4668b83,
0x89ffe403c4660403,
0x1144e524668d82,
0x1144c50b0a68d82,
0x450f8b81d2370a48c84,
0x8a3e28da2f02e8e83,
0x8a2e2908404760583,
0xdd02908404768b83,
0x114ac5254768f82,
0x114ac5230aa8f82,
0x45276a81f23f4741504,
0xc698a24448e0703,
0xfb98a24448e8b83,
0xd0d4924a08496c3,
0xc6c2b4a504a60903,
0x8ab62b4a504a68b83,
0x115e63a34a69602,
0x63a515ec232590b09484,
0xb091d3a600580b83,
0xb091d4a6045c0b83,
0x8b171d3a600589003,
0x8b662e1a704de0143,
0x8b7e2db80425c9c43,
0x8b9a2e48114e29d03,
0xc70cc03c4ea0403,
0x8b8ecc03c4ea9c03,
0x117645d34ea9e02,
0x117645d101e9e02,
0x59a8913c80c01c9d04,
0x8bbfb70404fa9c03,
0x8bbbb70404fa0583,
0x117c45e902aa002,
0x5c0b58092810289f04,
0xbad592865120703,
0xebd592865129c03,
0x716185c0d28d088a204,
0xf84317a9252a0903,
0x8c42317a9252a9c03,
0x63ab19054d820044a504,
0x1670645534a8c2,
0x16721c51ca8c2,
0xce51d6aa20580b83,
0xce51d7aa24e00b83,
0x8ca31d6aa2058a083,
0x8ca31d7aa24e0a083,
0x8cf6344ab25624bc3,
0xdcd18a92e1ecacc3,
0xc8834a83c56eac83,
0xf5c34a83c56e0403,
0x11a7c69956eae82,
0x469b1a855d85201cad84,
0x8d56353817566af83,
0xffcf904057eac83,
0xd74f904057e0583]
private def records46 : List Nat := [
0x11adc6b157eb082,
0x608b5161854028af84,
0xbdda72c85960703,
0xf75a72c8596ac83,
0x11b6c6d308ab382,
0x7861b740d2cf5941104,
0x8dce37aad45aeac83,
0xbec37aad45ae0903,
0x63b11c1d6e858044b584,
0x19437e5a0b942,
0x194070b5b8b942,
0xba11d9ae40580b83,
0xba11daae45640b83,
0xf411d9ae4058b103,
0xf411daae4564b103,
0x47431d242e2f30bc0184,
0x8ec63a78325e4bf43,
0x47551d6c302f90141884,
0x8ed23b98666020403,
0x8ed63b9866602bf03,
0x47791dfc3230501cc004,
0x8f4a3c283a608c4c3,
0x8f0e3c886a6160583,
0x8f123c886a616bf03,
0x47971e743430f028c284,
0x8f563ddb166320703,
0x8f5a3ddb16632bf03,
0x47c11f1c0d31d0dcc604,
0x47cd1f4d908420d8c704,
0x8fae3f2b2464ebf03,
0x8faa3f2b2464e0903,
0x47eb1fc41132b0e4c984,
0x47f71ff42332f0e0ca84,
0x1204c7ff640cdc2,
0x1204c80165ccdc2,
0x90171dbb360580b83,
0x901b1dbb36058c483,
0x901b1dcb365f8c483,
0x1210c83d0bed182,
0x9092431b4f6a0d1c3,
0xf144378666aa0403,
0x90ce4378666aad403,
0x487521ec32359078d504,
0xd6d6c03a6b0d9c3,
0x91164438176a2d783,
0x910644686a6be0583,
0x910a44686a6bed403,
0x1225c8916bed882,
0x4893226434363080d784,
0xbf9f936a6da0703,
0x9153f936a6dad403,
0x48bd230c223710dcdb04,
0x48c9233dba8420d8dc04,
0x91a6470b786f6d403,
0x91a2470b786f60903,
0x48e78eedc08700e4de84,
0x91fa47c846700e143,
0xcf11deb8a0580b83,
0xcf11dfb8a6a00b83,
0x92131deb8a058d983,
0x92131dfb8a6a0d983,
0x928649d8323e4e743,
0x926e4a3b9b7380cc3,
0x92724a3b9b7387cc3]
private def records47 : List Nat := [
0xc550c07c7420403,
0xa890c07c742e703,
0x12577cc01ee902,
0x62c4a81d3a501ce804,
0x92d24b2b9d02eea03,
0x92c74a07e752e703,
0x92c34a07e7520583,
0x125d496d02aeb02,
0x125d496f752eb02,
0x6b45581f3ad028ea04,
0x93164c1b9d03aed03,
0xb404c7bb276a0703,
0xba84c7bb276ae703,
0x1266499376aee02,
0x4995266c0d3b9100ed04,
0x933e4e5bc7790ee43,
0xdd44d0842770f243,
0xac0a13be7820903,
0xac8a13be782e703,
0x126f49b5106f102,
0x54c841e2822104f004,
0x9751e0bce0580b83,
0x9751e1bce7380b83,
0xdf91e0bce058eb83,
0xdf91e1bce738eb83,
0x94125009f2008f7c3,
0x9423c407c7c6f783,
0x941fc407c7c60403,
0x718cd1f380c01cf884,
0x944fde07e7d60583,
0x9453de07e7d6f783,
0x76028f4093ef028fa84,
0x948a52abf47ee0703,
0x948e52abf47eef783,
0x94a2524bdf03afd83,
0x1297ca597eefe82,
0x4a5b29840d3fb100fd84,
0xe8c53cc008060903,
0x94d653cc00806f783,
0x4a7f2a14114071050084,
0x951e54582080d02c3,
0xca91e2c100580b83,
0xca91e3c107bc0b83,
0x95371e2c10058fc03,
0x95371e3c107bcfc03,
0x95ea5788118530b03,
0xd7c57b87c85a0403,
0x95de57b87c85b0a03,
0x12c04af907b0c02,
0x12c04afb85b0c02,
0x4afd2c0c324310790b04,
0x960e596c3d87d0c43,
0xbd5d103a8610fc3,
0xde858a87e86e0583,
0x961a58a87e86f0a03,
0x12c7cb170830e82,
0x12c7cb1986f0e82,
0x4b1b2c843443b0810d84,
0xae459fc4288a0703,
0x966259fc4288b0a03,
0x4b452d2c224491011104,
0x4b512d5e268420d91204,
0x96b65b4c508a70a03,
0xba45b4c508a60903]
private def records48 : List Nat := [
0x4b6f8f262c8701051484,
0x970a5c08468b11743,
0xbfd1e5c620580b83,
0xbfd1e6c628500b83,
0x97231e5c620590f83,
0x97231e6c628510f83,
0x97b25ea8118eb1e03,
0xde4da07c8f31d03,
0xc40da07c8f20403,
0x12f94bdd07b1f02,
0x12f94bdf8f31f02,
0x4be12f9c0747d0791e04,
0x97d7a907e9031d03,
0xfc9a907e9020583,
0x12ff4bf50832102,
0x12ff4bf79032102,
0x6ecb680a4850812004,
0xce9b148a91b1d03,
0xa91b148a91a0703,
0x4c1d308c224911012304,
0xcec61481a9212843,
0x985a61dc969331d03,
0xc0c61dc969320903,
0x4c418f3e4f8221052604,
0xadd1e8ca68e80b83,
0xadd1e9ca60580b83,
0x98bb1e8ca68e92183,
0x98bb1e9ca60592183,
0x1327cc970c72e82,
0x996e65981197f3083,
0x995e65c87c9860403,
0x996265c87c9872f83,
0x1330ccbd9873182,
0x1330ccbb0cf3182,
0x4cbf3314324c70cd3084,
0x9992677cd39a931c3,
0xe8866583a98d3543,
0x99aa66881797f3303,
0x999bab07e99a0583,
0x999fab07e99b2f83,
0x13384cdb99b3402,
0x13384cd90d73402,
0x4cdd338c344d19981a84,
0xe00680cd89b60703,
0x99e6680cd89b72f83,
0x4d073434374df1013684,
0x4d133466718420d93784,
0x9a3a695ce69d32f83,
0x9a36695ce69d20903,
0x134d4d2f9d33b02,
0x4d3134dc394ed1053a04,
0x13504d3b9db3c02,
0x4d3d350c234f10e13b04,
0x1ae0d479e13e42,
0x1ae0d459c53e42,
0xcb51eacf80580b83,
0xcb51ebcf897c0b83,
0x9aa71eacf80593503,
0x9aa71ebcf897d3503,
0x854e15e96e2da0cc3,
0xa482f1802fe0ec3,
0xc85a2f1802fe5cc3,
0xc85e2f1802fe1943,
0x13403310e26602]
private def records49 : List Nat := [
0x134243d3266602,
0x134243f0e66602,
0x924041c638a0ec3,
0xc886041c638a6e43,
0xc88a041c638a1943,
0x11084030e27782,
0x110a4591067782,
0x110a45b3b27782,
0x2206c8ba1c0ec08208c77c5,
0xc906299a3f4808cc3,
0xc90a299a3f48014c3,
0x546921c1d0524649044,
0x7288f8525ad00889184,
0x39447c647418a4b0889185,
0x8bae2fca815040343,
0xc9662fca815049d43,
0xc96a2fca8150403c3,
0x61a92dc0600e4e8a0c4,
0x64cd932c10022528a8c4,
0x8d3a35fac358814c3,
0xc9c235fac3588adc3,
0x50a938c2900e56cb144,
0x64ff93ec2c0225acb944,
0x3285ca121702f006064bf45,
0x23b0ca1a1800506206cbec5,
0x328aca2619007300074c4c5,
0x23d1ca361a00a30a07cc445,
0x194865236421083601a0dcc606,
0x194a652b08ccbc380220e4c986,
0x908329cb4f6a01743,
0xca6f29cb4f6a017c3,
0x32a0ca7e1901e354074d9c5,
0x122765496bed902,
0x38d4a961a02035e07cd945,
0x195465536ea108360440dcdb06,
0x32adcab21c03937a08ce145,
0xcade4bebad75c03c3,
0x4aa95c41d00e740ebc4,
0xcb0b2c4bc7790ed43,
0x32c5cb0e068403b4084f245,
0x1270e591106f182,
0x2ec4b26088413c008cf1c5,
0x6f0968c0600e7c4fc44,
0x32ddcb720884140204102c5,
0xcb972e8c3d87c0f43,
0xcb9b2e8c3d87d0b43,
0x32e9cb9e1901e42c0750fc5,
0x12c965d90830f02,
0x12c965db86f0f02,
0x2593cbba1a02043607d0f45,
0x1978e5e589a108360441011106,
0x32f6cbd61c04145208d1745,
0x97c6602c8590c03c3,
0xcbfa602c8590c0f43,
0xcbfe602c8590d1e43,
0x5ec98040703c8f121c4,
0x3309cc221104048c0352845,
0x13294c9d0c32f02,
0x132966230c72f02,
0xcc57318cd39a930c3,
0xcc5b318cd39a819c3,
0x3319cc5e190334c20753545,
0x1339ccdf0d33482,
0x1339e63b99b3482]
private def records50 : List Nat := [
0x1339e63d0d73482,
0x2674cc7e1a26606a07d34c5,
0x199166479c61083606e1013686,
0x1994664d9d33c02,
0x1993e65308d3c4380721053a06,
0x64ab8f944508925c9c44,
0x659d8f94450893e4f7c4,
0x659d92a53826f3e4f7c4,
0x31f4cd1a0393a28313025c5,
0x31f4cd7e039f13f113025c5,
0x3343cd7e039f13f1502a085,
0x8bde01a89412ea003,
0x59092fd408144f82584,
0x59096a5f78147d42584,
0x4ca9a3c112945462b04,
0x2654d82088414028162b05,
0x3208cd020e91924121041c5,
0x3348cd020e919241586b105,
0x3208cd2a0395b2c521041c5,
0x333fcd2a0395b2c547e9005,
0x5c2924c1f23f4744184,
0x5c293b56181457c4184,
0x649193b56181457c8f84,
0xee9d50271322a03,
0x81631fb8c20660e43,
0x816e05983607030c3,
0x815f1fb8c20660dc3,
0xa352008d019e0f43,
0x63fd9004680cf02230c4,
0x63ff8fec1e0c20743444,
0x15a90c19c1042,
0x40dd901c2001607c33c4,
0x40dd9024200c207c33c4,
0xa192028c302e3383,
0x82220868d104e3803,
0x82132068e10480983,
0x82172078e11843403,
0x1054d8ab1f20d42,
0xb15723d83245e3e43,
0xb15726d92e5663e43,
0x64db91f51722d25cacc4,
0xa5d20e93f2800f43,
0x641990749f9400224cc4,
0x6421906c1e13201c5044,
0x1400b827c1042,
0x422d9094201320284fc4,
0x9712118172664f83,
0xf4df10272825403,
0x84b32149512640983,
0x84b72149512645003,
0x858b3329802fe19c3,
0x642b9994c017f0225bc4,
0x10b764352fc1ac2,
0xc86b2188172de5f83,
0x3219c8720f8bf8680d45b85,
0xe198f0273026483,
0x9fd3389c638a1f43,
0x644199c4e31c50226d44,
0x147244f3881fc2,
0xc89f22381736a7103,
0x3224c8a20f8e28680fc0585,
0x3225c8a20f8e28680fc6d05,
0xcbd3e02738e7603,
0x87e722a9d90487183]
private def records51 : List Nat := [
0x87e322a9d90480983,
0x87e722b9d93687183,
0x87e322b9d93680983,
0x9c5232a044061f43,
0x645f9195022030227dc4,
0x646791843e01001c8144,
0x13a8a44041fc2,
0x447991a43f1f602880c4,
0x447991ac3f01602880c4,
0x9492368173ee8083,
0xaf0f002740a8503,
0x894b238a153ec0983,
0x894f238a153ec8103,
0x894f239a150488103,
0x8a7b24aa470389003,
0xdbd24aa470380783,
0x8a7b24ba4745c9003,
0xdbd24ba4745c0783,
0x8ace2b1a4104e9483,
0x8abf24da530480983,
0x8ac324da530489003,
0x8abf24ea5345c0983,
0x163857f4b09842,
0xb1d24ca4a0849843,
0x8c1230281f506a203,
0x8c03260a890380783,
0x8c07260a89038a083,
0x8c03261a894e00783,
0x8c07261a894e0a083,
0x8c4b263a950480983,
0x8c4f263a95048a083,
0x8c4b264a954e00983,
0x8c4f264a954e0a083,
0xdf518c9301f0acc3,
0x631793655912f0703e44,
0x8d9e365ac503eb283,
0x8d93277acb038b103,
0xded277acb0380783,
0x8d93278acb564b103,
0xded278acb5640783,
0x8dd727bad75640983,
0x8ddb27bad7564b103,
0x8dd727cad70480983,
0x8ddb27cad7048b103,
0x1943e69d0c80381d3130cc0406,
0x1944669d0c80381d3130ccbf06,
0x1945e69f0d00501f3110d40586,
0x1946669f0d00501f3110d4bf06,
0x8f6728eb19038c483,
0x8f6328eb190380783,
0x8f6728fb195f8c483,
0x8fbb292b275f8c483,
0x8fb7293b270480983,
0x8fbb293b27048c483,
0x194ee6a90c80f01d3670cc0406,
0x194f66a90c80f01d3670ccd406,
0xcd572a18176a2d903,
0x195166ad0d01001f3650d40586,
0x1951e6ad0d01001f3650d4d406,
0x915f2a6b6d038d983,
0x915b2a6b6d0380783,
0x915f2a7b6d6a0d983,
0x915b2a7b6d6a00783,
0x91af2aab7b6a00983]
private def records52 : List Nat := [
0x91b32aab7b6a0d983,
0x91af2abb7b0480983,
0x91b32abb7b048d983,
0x928a4a08363e8e743,
0x927f2b3b9c0667d43,
0x927f2b4b9c3e67d43,
0x32b5cd6a0e8073af0f80405,
0x32b6cd6a0e8073af0f8e705,
0xcaf72b9b9d02eeb03,
0x32bacafa0f9d68140fce705,
0x32bbcafa0f9d68140fc0585,
0x930f2c0bb5038eb83,
0xf512c0bb50380783,
0x930f2c1bb5738eb83,
0xf512c1bb57380783,
0xa612c6bc10480983,
0xfbd2c6bc1048eb83,
0xa612c7bc17380983,
0xfbd2c7bc1738eb83,
0x94a652781f7e2fd83,
0x949b2d5bf7038fc03,
0x94972d5bf70380783,
0x949b2d6bf77bcfc03,
0x94972d6bf77bc0783,
0x94df2dac030480983,
0x94e32dac03048fc03,
0x94df2dbc037bc0983,
0x94e32dbc037bcfc03,
0x95e7362c3d87c1f43,
0x65c59b161ec3e0230a44,
0x1971e6c70c80f01d43f0f80406,
0x197266c70c80f01d43f0f90a06,
0x12c466cb8781fc2,
0x197566cd0d01001f43d0fc0586,
0x1975e6cd0d01001f43d0fd0a06,
0x966b2efc450380783,
0x966f2efc450390f83,
0x966b2f0c458500783,
0x966f2f0c458510f83,
0x96bf2f3c538500983,
0x96c32f3c538510f83,
0x96bf2f4c530480983,
0x96c32f4c530490f83,
0x97af36bc8590c1f43,
0x65f79b5e42c860231d44,
0x32fccdb20381e4870f91d05,
0x32fdcdb20381e4870f80405,
0x12fbe6099081fc2,
0x3301cc16052428400fd1d05,
0x3302cc16052428400fc0585,
0x981f306c8d8e92183,
0xee1306c8d8e80783,
0x981f307c8d0392183,
0xee1307c8d0380783,
0x986330ac998e80983,
0x986730ac998e92183,
0x986330bc990480983,
0x986730bc990492183,
0x66259b8669cd40232fc4,
0x1989e6e50c81981d4d50f80406,
0x198a66e50c81981d4d50f92f86,
0x1334e6e99a41fc2,
0xcdd331a81797f3483,
0x198de6ed0d01a81f4d30fc0586]
private def records53 : List Nat := [
0x198e66ed0d01a81f4d30fd2f86,
0x99f3320cdb0393503,
0x99ef320cdb0380783,
0x99f3321cdb97d3503,
0x99ef321cdb97c0783,
0x9a52692cd504f3a03,
0x9a43324ce997c0983,
0x9a43325ce90480983,
0x9a47325ce90493503,
0x193163db15a0c54781a088a206,
0x11b864f308ab402,
0x31eec9ea069650445a29285,
0x193d63df23a0c56881a5941106,
0xd0ff341a4b5a09183,
0x129965b17eeff02,
0x196ce3d915a0c5fe81a100fd86,
0xb791f589812e03c3,
0x63eb8f9c0888b13025c4,
0x688b9bed3a28313025c4,
0x688b9bf5f13f113025c4,
0x12f93802a2582,
0x97d1f78171162583,
0x63ed9c044ba800282284,
0xe7d381a814f82583,
0xe7d382bef7d42583,
0x89f627b8361f08bc3,
0x44f39ced1712e5660dc4,
0x191fe70b074904841070788b86,
0x1920670b074904841070780406,
0x1920670d07490561ac40780406,
0x8a0b33ea3f4800f43,
0x1923c51d0828f82,
0xc91f244a2f02e8f83,
0x3245ce260f91f9060800585,
0x3246ce260f91f9060808b85,
0x68859e64212615a09184,
0x19e6668523a0c4222460849846,
0xcd0b44081a594b448e8310889187,
0x3257d11ea0c4c0970780405,
0x3258d11ea0c4c0970789c05,
0x668992b408a71502a084,
0x64b9a265408960809c04,
0x64bba265408960800584,
0x1937670f01cb1484107078ac86,
0x1937671101cb151fa40078ac86,
0x1937e70f01cb14841070780406,
0x1937e71101cb151fa400780406,
0x8d23349ac35880f43,
0x3464d14a0e920ac35880405,
0x193ac6a9082b082,
0xc9d7272817566b083,
0x3273ce2ab0c0a106080ac85,
0x3273ce2eb0c0a23e080ac85,
0x3274ce2ab0c0a1060800585,
0x3274ce2eb0c0a23e0800585,
0x32cfd122fc44c0970f8f785,
0x1967e6ff01cfc540a820f8f786,
0x32d0d122fc44c0970f80405,
0x65a5a26df78960fc0584,
0x65a7a26df78960fcf784,
0x194b66a10841b00d06e630cdc6,
0x1995e6ef0841b0370809b53e46,
0x633d9cc41202608c3944,
0x633d9ccc610d008c3944]
private def records54 : List Nat := [
0xc6772058c304a3903,
0xc6773978d104e3903,
0x63699d2c990262aa0884,
0x63699d34991402aa0884,
0xc6cf21393304a5503,
0xc6cf3a48272825503,
0xccd721d96f04a6603,
0xccd73ac8273026603,
0xccf32299b504a7783,
0xccf33b382738e7783,
0x19da667b0e0208231df0487186,
0x19dae67b0e0208231df0480986,
0x19db667b0e0208231df3687186,
0x19dbe67b0e0208231df3680986,
0xc8ef2379f704a8603,
0xc8ef3bf82740a8603,
0x33c0c8f2864110823ec0985,
0x33c1c8f2864110823ec8105,
0x33c2c8f2864110820488105,
0xc93f3c7a4104e9603,
0x33c8c9421192c8580480985,
0x33c9c9421192c8580489005,
0x33cac9421192c85845c0985,
0x33ddcd2e160112e55640985,
0x33decd2e160112e5564b105,
0x33dfcd2e160112e50480985,
0x33e0cd2e160112e5048b105,
0xcf974718420d806837337038c487,
0xcf9b4718420d8068373370380787,
0xcf9f4718420d8068373375f8c487,
0xcfa335184665e1c0110725f8c487,
0xcfa735184665e1c0110720480987,
0xcfab35184665e1c011072048c487,
0xcfc3357b750841b02206e038d987,
0xcfc7357b750841b02206e0380787,
0xcfcb357b750841b02206e6a0d987,
0xcfcf357b750841b02206e6a00787,
0x19fa66b10e01c8233856a00986,
0x19fae6b10e01c8233856a0d986,
0x19fb66b10e01c8233850480986,
0x19fbe6b10e01c823385048d986,
0x657f9adde3bc873a0744,
0x1a0066b9034200213c9038eb86,
0x1a00e6b9034200213c90380786,
0x1a0166b9034200213c9738eb86,
0x1a01e6b9034200213c97380786,
0x1a0266bd044208233c70480986,
0x1a02e6bd044208233c7048eb86,
0x1a0366bd044208233c77380986,
0x1a03e6bd044208233c7738eb86,
0xd063367c4d0841b0220800380787,
0xd067367c4d0841b0220800390f87,
0xd06b367c4d0841b0220808500787,
0xd06f367c4d0841b0220808510f87,
0x1a0e66d10e02082345d8500986,
0x1a0ee6d10e02082345d8510f86,
0x1a0f66d10e02082345d0480986,
0x1a0fe6d10e02082345d0490f86,
0x1a13e6db0882000d4a18e92186,
0x1a1466db0882000d4a18e80786,
0x1a14e6db0882000d4a10392186,
0x1a1566db0882000d4a10380786,
0x342bcc3327c110828e80985,
0x342ccc3327c110828e92185]
private def records55 : List Nat := [
0x342dcc3327c110820480985,
0x342ecc3327c110820492185,
0xd0db4728420d81b8404f90393507,
0xd0df4728420d81b8404f90380787,
0xd0e34728420d81b8404f997d3507,
0xd0e74728420d81b8404f997c0787,
0xcde343acd504f3c03,
0xd0ef3798469e21c03908297c0987,
0xd0f33798469e21c0390820480987,
0xd0f73798469e21c0390820493507,
0x12a35f4822ff02,
0x2fa4e12088414021590445,
0x187b2c6e8e2c2,
0x187a9350e01c82335004ce2c6,
0x187a9370e01c8233506cce2c6,
0x187a9390e01c82302404ce2c6,
0x187a93b0e01c8230246cce2c6,
0x13815878cf3c2,
0x138293f0342002101c75cf3c6,
0x13829410342002101c03cf3c6,
0x13829430342002139c75cf3c6,
0x13829450342002139c03cf3c6,
0x24eed27af1dce81d062f385,
0x19e8b8389918c2,
0x19ea9570e02082342804d18c6,
0x19ea9590e02082342887d18c6,
0x19ea95b0e02082302404d18c6,
0x19ea95d0e02082302487d18c6,
0x15f8c5193d29c2,
0x15fa95f0882000d47490d29c6,
0x15fa9610882000d47403d29c6,
0x15fa9630882000d01c90d29c6,
0x15fa9650882000d01c03d29c6,
0x32b1d30e1c0390466a0d985,
0x32fad33a1c0410468510f85,
0x330fd34a1104001a8e92185,
0x2f251420e92090820e8b85,
0x2f251460e92090820e0405,
0x2f251820396290820eac85,
0x2f2518a0396290820e0405,
0x5c8a2b41f23f20c0584,
0x5c8a2bc1f23f20c8b84,
0x5c8a3456181420cac84,
0x5c8a3556181420c0584,
0x18bc5ea10600fc2,
0x1a70dd710607dc2,
0x1a70e27345c0c02,
0xe80fe18ac50422c3,
0xc9a67b0aa201e9c03,
0xef0c1ca6045c1043,
0xd38716b8d01860c03,
0xe2116c9b4060e743,
0xe211cfa1903a7dc3,
0xe81383a945462b03,
0xc97b44b8975002283,
0x65bf3db60839c75ef784,
0x55a8b75a89f65660b44,
0x69c36b7cc003f08609c4,
0x68a9a34d6181447cac84,
0x68a9a35d6181447c0584,
0x6507a46c2c022564b104,
0x740a604414021590444,
0x3190d0fa2b418a8f088a205,
0x2fc510647418ad1034b285]
private def records56 : List Nat := [
0x3190d1122b418bfd100fd85,
0x3e75166474222460849845,
0x3453d18603962a3f480ac85,
0x3453d18e03962a3f4800405,
0x3345d1b6fc540a820f8f785,
0x32cdd32606840042738eb85,
0x1d01ff112e0f00727015809c6,
0x17e28b5034b296891d0629186,
0x194d69250841b00d06e5f8c486,
0x1997e9730841b03708097d3506,
0x890d4da2e01e1141f8277fa0b47,
0x62d18bb52083c0800bdce82d45c1108,
0x64e7f7ee01c04845c0b81619803e71c6,
0x684d9d1f2418899c850fc4f84,
0xd1eae1ad81502bfbe895206965406bb53574d48e06a120245083d5f04e0a89922e104e74171b43ee0f49983b330110b,
0x1a6f5e4412415a45784a3cc12831f8a81c541222c7a837845c0f84102e3687dc1e933076660a,
0xd21f4798c8864411334085505,
0x33eece8f921c960525b1b2c19505cea79842da17b5a624d2041d5049a848091420f4f85307cd1388b81f08205c6d0fb83d2660ec9,
0x134a9c19ecde4d7234d80f434c4a98f9fdd8c959cb99d1f2418ac08d96a0bd0976a6ae9a935090122841e91703e1047dde7ca75a20f49983a020110c,
0x180f4347e1201211703e0741144,
0x19cfea058d95aca82e773d0976a83e9aba6a6a11a834d424048a107a7c2f8a43f82711703e1040b8da1f707a4cc8,
0x3159c6731a6a28f2280e40908b81f03d03e1045,
0x69277b3e7c3408ee265b9ccc1ce9b465e4c807010074778230700e46001116e5661a50,
0x3493bd9f3e1a046cb4753a9a253efd05f50b9c864535b4d7c59b0abd3be3158560521f47a8c8380f5163a648b55c8b81f0823687dd9783d2648102000e0200e8cc1de08c71813a3e5865515,
0xa60b44ad17aa951bb3cfd3c3409d3cf1948c47bee816051e31b2d43269514f3d99e97ae469b01ebfbf5018684a41d89531f3fb8e0f8499f268d21fc4a5f298c7d2ded4272b3193b9b97350aaed4d4e854d59a8485097c1383d0908b81f08205c6d0fb83d0880e89,
0x344aa60b45fd17aa951bb3cfd0274f3c6527bee800c4da1f7038a3dfe93208807c2007c02008cd,
0x3478c6ca0c49901f0445545,
0x2982d12b45eaa546ecf3f409d3cf4f5c65248091420f48b8da1f751eff49904403e1003e01002e2b4d,
0x132282fa6bc1f082080118380680fd0a08,
0x2724fbf4d6b57b511a7bb3a9a25ce42c9655d6154068b2644a41c380908b81f08205c6d01601f0800ec1284604e10cd,
0x2724fbf4d6b57b511a7bb3a9a25ce42d481a5957585501a2c990e08b81f08205c6d01601f0800ec1284604e660d,
0x2d5ed0d74178c207c6d02043d9a61a03516e6a21f8b,
0x193ae04b112a8a67df9d56753cc0e4378c885a92da5be951f6926902a27a8967a94c163f1b123f3a884709966983e6ad2e7a90fa876773959cb95da9a98fa5bd933e4d1d0a9ab35090a12f82707a1211703e1040b8da1f72641102003b08c05cc,
0x19f1e753cc07a785a921f69269020ea80d2c44a84d35048a107a94c49c45c0f8171f703f2142003b02c050a,
0xbfbe4a41ce7ebc91a6825c251eb600c5516d45638541bc543750fd43b3b9cace5caed4d4e8550ac7d2dec99f268d3566a121420f57c1395098908b81f08205c6d0fb83d0881189,
0x16af67df5c0686ba0be753390de44b9c32216a4b696f4b2951f6926b8134c485403034a8bea1ba8569ab1c0d424048a107abe2659a60f9ab4b9e2711703e1040b8da1f707a1108,
0xd37af220920af31c20241a3f090546224541bc22e07c208171b43ee0f47,
0x1a04e8dda7ae3292407a1211701c7fa07c3e01012e2b48,
0x2982c7e34fbc7e751ae7d3e4bd9efddd3733b9b192b4efb434ae03435d09a10f4246613a9a2e07ce74da1f77fa0f02c02204e4208381f264094bf3119a61f93,
0x3275c09622551b9bc3d3c2d4b7d243ed24d20544f512d21f505e846a121163d083d4a6332cc7d2de939519d423159a403241920af09506f14dea09cc024fc0908b81f08205c6d0fb84608a07c9,
0x698b392c263ddabd4f76a2344b304b21693aae7f1d164c89483b4ca8e7848acc12a845f84807035090122a0de2841eb9a7c09ca8cd1703e1040b8da1f708c1148,
0x3423cee6c64ac7dc1e48740880c5,
0x7328ce41881f04e3444,
0x63659cfe8f306207c9f81104a4cc6,
0x14c1688da2e68df79a79fa04e9e78ca4f7dd029277b3ea41a5f4de1e9e8699f1d3dd9d4f300620f84139d3687dc0e28f65eff67883c08c1100f81402c4fc3f1de0e01c8b70115665f9a,
0x18d9673fa82f421e84845c2080f93f0224cc6,
0xbf47166d48624458f420f49922d522a2e07c208da1f751ecbdfecf10781182201f0280589f87e3307781396e022acd7,
0x68f570d5ce81f04e5044,
0xd48f4dbd373e35493014d5d3d9eb91a6c07b72547e6a091163d083d22e07c208da1f751eb4597bfd9e20f02304403e0500b0cf27e1f8839983bc09d7,
0xbfbf525929073914c79013ffb59922813beb97222547ba12ed4d5d35351d8e06a120245083d3e17c499f268d21fc4a5f298c7d2deccab32c939519a2e07c208171b43ee1187,
0x67ff9df5ac112a3dd0880a6a74ca63d20c4834a936a33be1f0a109c350901e84845c0f84102e3687dc6,
0x60c8b8c64062e74171b43ec08c6,
0x34f5c7d4fbcb7f16dbb4cf510480f42422e73a0b8da1f604e0f1fb09701c0b4b,
0x1e712ca88e4e4c89483b4c7c2a53f1b3e18a779350908007011f6a118ace8f5831e4a6f504e60120d1209055f8a42e815d0a90da9462c7a93c7a1211703e1040b8da0450381f88,
0x29352eb32dbf8e7e9a042f86989a129272588954aa6a121a1521b508c566f2537a827300906890482afc5217528c58e240f5527a2e07c208171b408a0707,
0x1a5d5269020e996dfc73f4d0212407a1211739d05c09c0f0400780b48,
0x39152ebfd24d201203d0908b9ce9b43ec0780ecf90846649,
0xb1ef0b1c8f3ed5cff1bf8e309ce9b43ec09c1d8400786609,
0x1a96e0ea976659a966a577929bd4139890562b304834a845f848070a42f42a436a518b1ea4f1e84845c0f84102e3681146,
0x137a97d9955701b0a659c88fd34f75124b21680f64eab9164c8544d240a54e9ed24378b4a5f180070a42e78dd0a90da9462c7a93c7a122a5f45c0f84102e3681086,
0xd37af220952ef3101ec56720a824380688b81f39d3687d8138e43304709,
0x3417a25982809642d7203e850340c01c687a0ec7,
0x2f3ecfbec7bcea7980c207ce74fb3650805f87,
0xd2fb430d853a8e44811aa89922ccb5c4209ce9b43ec660ef0463007181d4f12fe714d]
private def records57 : List Nat := [
0x682f44b9ca9a6a67391fe33229af4ca001840f84139d3687d8cc1de08c600e303a9e2100e,
0x3414aa91d2248a43a2a04003822e07ce74da1f604e340e343f074104b,
0x9fa732eccb74bbccab535d4db5329914d7c9d57265990684a41d8954c3485d4a300549e380f424458e8b81f08205c6d05,
0x3533b2c7250c34c5d2fbbd2a91d561276044a190f22c15f01ed42238091163f3532accb26254de2a2648b55c8b81f08205c7d82019804e0e89,
0x5e7db0a9ada62c544c916184e75c59f6330d986,
0x185aa71abaa67392a73e68c4a9be2c71c11703e1040b8fb04033009c8,
0x2f3ed854c2d2f753aa2c990a838458fcd4cab32c989537a2e07c208171f60806607,
0x2f22c07a8b81f04208c0e85,
0x742d3290d85064ac20ca6860af350901e84845c208dabcf8c67d8210460e10f8a,
0x74cb8214350901e84845c6d5e784238e77c6,
0xd33f5849d53ea598119153da2e1046d5e7c633ec100210460761c0b,
0x33a9d0d30b4ec2897386f7b49652dfa654fb0a4b153fd4f26a1203d3e1cf4cb26254df074809354ee2422e07c208171f60801187,
0x686165b7a8e92ceb2a67c0880f6b42390c8a5be98fa6ae92d82bea7d8512003034aa05269020ea9dc70350901e8488b1df0be2659a60f9a312a6f45c0f84102e3ec1006,
0xa23b46cd173446d1bf3b0a25bd548b423d08af34f3fe35353409d3cf194c6cb061efba00c9486f5950ae84406994c7d4fb0a1a8480f4243e17c499f268c7d2de989537e49541a2e07c208171f608477c7,
0x5e7dfea933d3120a8ff32b9299fa9e6b09600caa15269020e1c0d42407a1222c77c39ea60f9a312a6f502a8345c0f84102e3ec6646,
0x1a1a67539d8512e70de8592ca5f6ae7ceeb07f7ea79aa14709956659312a6f1513245aa8745c0f84102e3ec1086,
0x17e8e75379f686980a676144b9cab86103e73a6d4fb1983bc09c1e03a9a6710c,
0xd04fbd2a91d55166f5c88a52fb4d0e64f9dd60fef9298955128b2642a550ea0550638091163f3d32accb26254de8b81f08205c7d85,
0x344ac5934dfd17f45ee7d507bc950ad46b413ef4aa474f8521fc47d2ded3566a1217c2a53cfd3cf267c9a26254df50889142551a3d22e07c208171c687e0e8842c315a714b,
0xc593522d36f45cd11b45bd11750ae48e451bf814ec289551ef34f3f409d3cf1949efba01a5487cf671a6e85ae535701ed4226a120245f1267c9a3487f11f4b7a6254df42551a3d1908b81f08205c118121c687e0e89,
0x7025012cb92a913229a1cc9f3bac1fdf253121c048e78c4a9bc544c91645c0f84102e33010c6,
0xbf77164d3734fbd37b6020920ad493cc709479825063f0246811f8c7e68b81f39d4b21180f80e0204fc4b8ac04a114d,
0xd42b81547a645353057d52b487e8151ae7c314ee6c64ffe854cec289259d65407a1101a6531f53cd5262a1a848091163d41bc3e17c47d2de989537d095468f48b81f08205c6605,
0xd0d33b0a25984ea60f8dacd32fc7105,
0x34cfd612c49d53ea5954cc2d53cf3ded6986a3e06f52de934cb26254df2012142551a3d41d54b8908b81f08205c1185,
0x6a994b21607c6d4c04d338c0ec6,
0xd42b51ee04854e843d0908b81f1b53ee07dd6c8787a7109,
0x172e58ca8567f7a09f7a8eaa9faa7576323aca6a60afa9f52003034aa6cdef6b4220296fd3298f49a4083aa97a12a8d9966f87c0c4a9bcd42407a1211703e1040b84,
0x2bb50974d8a743486d12b3becffed65116c64fee400e06a1203d090740b9550d4228b81f0820741f008040028ebc9,
0x1a63e14032a79350901e8489664c445c0f8da83a75c1086,
0xd21ae4a0b3d99a83d0908b81611d038b105,
0x576a12e9b1350901e84845c110200140fd1d06,
0x3164d12b45ed1baa94b8326ac7d2679efb4f3d02b3cee800c44c02c0f80402204004607159817264078d,
0x2a9517a78bc59344a83108008d598172642587,
0x32e0c7d46ed46b556d5573a3d3c34df9a5553890316808b84c02c0f80402213e20c8f82011d046070d,
0x1a62e5639f6ce408c1c03902402ed906,
0x332accbb4be882058118380720493507,
0xcac34c59c9533b2d430d56742555f487c07b5822c990684a41d89554b5518c4a0514ef25808a504f0579e97508ef4aa474960e03d0911638fc0d1d02e0a42c0d15509888b81f08236a7145,
0x1958698b058090230700e4d986,
0x68b93c5e2c9a234188980460f00893256625c8,
0x18f8f7d970681379a8dfaae69b7aa9e8479f673f9f667d7aadee265aa9937aab380a5164c89483a03da9e4708b1ce81a0c444a761791c8162e450052f1b24c08c882be0c19290f1e85c122ab51faaa145c0f8411b50481186,
0xccbb4b78800581083601c0dd3507,
0xcfb37132c877bcfb3a8d5326f557b3b9cfee854f5840554a934289a6242a0181a5577e35c8f2648a039181191057c1832521e381203d0911638fc0d0b8290b034554262556a8b81f08236a0905,
0x33eca1def3ed813a8cee63150c2854cfffd61017132d552d4f3508d5330629bc38458e3f0342e0d1550a253b0d56a4a56155f8908b81f08236b3545,
0x34c7cb326a1203d0908b816042038eb85,
0x18b267aba726c4a7ae3e7eee4d59706813a6e68b7a3767736333e42a67ffeb080ab0de4a6f504e628f319012831f879f60afa6b4c8393029f75409d4ee485aa79b09164c85449aabdab06144d094ac2abf9d8512e72ab5310702407a1222c7068e81705216068aa851703e1046d44,
0xd206990a8208e31b43be6605,
0x2982cf574e4d894f5c7d26acb83409d16f46ee7d3e48f4f4fdbd9efddd372f2537a827315058c809418fc1a8740b12b3193b9cefb4348b9912e03435cea79842c342249654f26f557a93558e0d55429a1203d091163d58a8b81f082058070211df08c1149,
0x34c1d25b2b082c0381083606e088d987,
0x6d2a5565f5321abda8a67df393b6ab25701a1ad12502753cc12cb9216a9e4701486837aabd49aac7ab141aaa85342407a1211703e1040b00e0423be1188,
0x6d2a5565f5100108360448510f86,
0x33fbcee6c64ac811d79f707480c5,
0x67ff9df5ac1101f3ad3ee8084,
0xd59e64357b514d0d6381203d0908b81f1b40841b2698446a25b82007e0d01a8d,
0x1ab579c9d4e16449404b2e4ab46ad379f4708b1c1a170521a2aa1ab148045c0f84104275e1b2698446a25b8a,
0xb053a3d5533ffa81569889602292b4faf430cea37132d0b2e031638fc2e0a43455435629bc8b81f08275b354223672de1f89,
0x1a2a68a763de829ab3e7518027f73d2ead1631548e92c6b112ab64702407a1222c70685c16068aa86ac5200e445c0f84104275e1b26a8446ce5bca,
0xd4cea032c8a50c7414d59f91401568aa91d258d6224381203d0911638342e0a4345543562a2e07c208213af0d9354223652dc1fcb,
0xcfbf3a9e610b55a3569b053a3d5533ff8c56034df1638fc2e0d1550d58a401c88b81f08275e111b3b500fc1009,
0xd5a35699000f9023af0747dc5,
0xd0d73a9e600fa6987e97c5f85,
0xcfb37132d571e45570dc8f2280e455bf56ed5af56d9c9db2401a559a6f557a93558e9a1203d0911638342e0a42c0d1550d58b561a2e07c2081601c08477c7,
0x29322ddb535b56f891561cb0a05c8292249654f20655ca0d55428b81f0820580702106c088d409,
0xa4c8b53fa9ee9bcd5ed5af5738e0480f424558b561d446892580d6610b0d0a05c953c8a55508192c55ca8b81f0820580702116e0d81109]
private def records58 : List Nat := [
0x69b9a6f69e3412157e62a0b19012831f81e84817058aa8600ab14708b1d1703e10411a1481001c1148,
0xd35b56fb57a9eea2d2055d22455d6c64ee62e55a700558a38458e405587511a24960359842c342817254f22955432c019572a2e07c2081601c0845b87,
0x6621a6a6a3db00629ffe755abb6aeb632773ab4e00a88d12503304b2e485aa799600cab9480ab0c70350901e8488b1c7e0685c14868aa86ac545c0f84102c0381086,
0x26953c3553d14f01ec0527a5cff72bcc2d56cae031638b03412955b9bd559a2c990698941832521f6141d5778f42e55422422e07c2081601c2de1f87,
0x3430cea2cb1802df3541d0640f85fc7,
0x1a1169b1632673f9dce9b7a6e5e4c91c863deaf3aa9e03d631548e92c6b112abc60c39064aadeab3a43ec2350901e87e0685c16068aa8434c493245a0eabbc4845c0f84102c0385bc6,
0x68a9a29ea67a0a4e4a6bdfe38027736b27655523a4cb301840f84139d38c810da19808c5f81d240022714e,
0xcee7569cff79150d3571a2557be613a98c207c209ce9c64086d0cc0462dc5f81d2409a6044f,
0x2724fbf4d6b57b511b914dccd67568d5a73fde45434d5c7984ea63081f08273a810841b408c1c03916e2fc0e962cd30201f91,
0x2724fbf4d6e613a983e08c1c03917e080d407,
0x3166d37f3a38c48b8da16e586419a89f702e4f89,
0x3310d3526a1203d0908b81601c0892185,
0xd3c357f8c560508ef3ed5fae453e34dcb18aa3588955f757c8e11638fc0d0b9562a648b1e962c55426922e07c208cc0462dc5f81d2c590f34cb,
0x5abdabf6a23cc06103e1046d0230700e45b8bf07e97e100c,
0xc7c7becb83409bcd46fd573493ca5f29a8f4ef67cf8f39f8894dcd47b4dbf8cf2648e4560b433e447cbd0ca6f5607580d54f01ed42238458e3f1d02e0b1550d58a4a069892648b41d57789157ae613a9a2e07c2081601c2fc0e87,
0x53ddac15125012cb92b071c01a14aaa1ab14940d3124c91683aaef122af545c0f84102c0385f86,
0x3003973511cadce50c68119f2e3081f08273a810da1de08c1c03903a0cc192428400fd2f91,
0xd24ef67d37f297d55f5028c5299d814f8d3733e1d47b3b9b192b397391561638458e3f1d02e558a4a2648b41d57ab2d711e962c2ed580d42269554f01ec2d5848d15508698955de2422e07c2081601c0801f87,
0x17b3e747a49e9bfa78652faabc6294cec09f0e9f1a6e6a3d9dcf22631023551ac44ab0d8b1c7e068e8172ac52513245a0eabd596b88f4b162b01a844d2aa9e03d85ab091a2aa10d312abbc4845c0f84102c0381006,
0x67d9a6b4230700e40e833064078d408,
0x3166bcfb588ce7f4f8d3dfe33c9454e48e4561f553c07a7a5dc4cb42d584d5ea8b2641a41d8955de380911638fc2c0d1550d58a8b81f0820580705,
0x1959aca36684ba2f462502c04507e3a05c14817c747bc9c1f8c855020f48,
0x6845631546b112a3868b9ac5552799763c5cfb5a6c62db769828c9e3638334019290da10d42407a1201a3a05c45c209ce82f3680746,
0x3422b18aa3588951c345cd62abb5363062a4f30c878b9f6b486c5b6ed45a6cf13944562758bd58a2e1d00d55431639a8480f42422e07c2083,
0xd08ac64ac0f23a20390e8105,
0x1a96e923996653149aa59a98f848acc120d1f84829a7a8261bde342170d42407a2513423b061211703e3687d81e39d8e88148,
0x6a5ba48e65994c526a966a63e12a0de01a8b9d2c8acc120d2a117e120a6c6b1b6b112350901e8944d08ec1848ac751703e3687d81e39d8e81fc8,
0x1a96e923996653149aa59a98f84a83783507a2513423b060d0128b9e2b37e1201211703e3687d81e39d08a0b88,
0x137aae3a7f44003e0841b03f17e0dd2f88,
0x4deaaf5701feb223f4eb23499fe3392a6785868ac862b3a845f8480702407a2513423b061211703e3687d81e39d0fc1148,
0x9bcb80d57b911fa759188007c108361b43ece743f01c0dc5f8b,
0xd34f30dfb42942d721a8480f42422e8e8110679992fe0ec7,
0x34d3cc37ed0d06a1203d0908ba3a0443326045,
0x675179f67d79f6596b88611f6078e74bf83a300d9c8,
0xa043db21df596d65753cd653593a4c381289a11d8328142588958dd63abb5363592d63e481a83d0908b81f1b43ec0f1cec740386649,
0x1a61655f08c1c03902e04cd406,
0x1a626c2e69e7d4086b31a8fe9a7986c52b92a794593215070350901e89423b061211703e3ece763a04419e6608,
0xa1df596d4f3594d647913cfbfd565f595a4d599a8142588958daed4d8d64b58fd63a381a8480f44a2684760c2422e07c6d0fb03c73b1d07,
0x3fc523b0e88d00926ab596bc8a381284760d169d66a877a401a0908b81f1b43ec0f1ceb5008e1f8110242fe0e8d,
0xd4b732dfb43442d59bd6474798c99146c7fd1203d1289a11d8330559aa4c2422e07c6d0fb03c73a665a80470fc074b,
0x1d31f0f6868350901e84845c108161990386046,
0xc2d5969f6078e74613672fe6007,
0x1acf6b3bac9eb391c0901e8944d08ec1a2d3acd52643bd200d04845c0f8da1f6078e74ccb5008e1f8a,
0xe98f85c00d1a8480f44a0908b8ef82c03871c5,
0x3414aa91d2580f21443f38a7185,
0x1a96e659ad06e006894121171df3687d9ce82c33271c8,
0x6a11ab3d2cad0c901e8944d08ec184845c0f81e42838c7146,
0x1a96e659f686885ab23c8bfa2407a2513423b064984845c0f8da1f673a0b0cc87e076074a,
0x30b5677593d692480f44a2684760c930908b81f1b43ece74161990fc0ec9,
0x359ed677db564ffd3cfb59fd4f35a5d64a89568f5a2a4c480f44a2684760c244003845a759aa2e07c6d0fb03c73a6647,
0xd84f3ed253598d47f4a9ca5f694a632f8d4a2295c8a0505e64559f592a25ce1203d269000e1169d66a9922d53c8a95a69284760c2422e07c6d0fb03c73a7107,
0x1b4a953ac865f1a80c1a4b2b4fa9e454ad362d3acd6001c0901e8944d08ec184845c0f8da1f6078e746,
0x1a656597b801a350901e894121171df73871c4,
0x19ff5ac1101f39c75a8084,
0x179162c54b094ad4c8ead54803e6f061211703e7387144,
0x34dbcf6e41c842cb01cac85,
0x1ac6e9b16326b596335c8d3742a42995fe2597350901ea227e04845c108fb03c73880c1611d20e0b8a,
0x1ac6e9b1350901e84845c0f1018444091d06,
0x3486b9282d6b34dbc995aef8c2c0b83f56b6e7ebf06a0f44a11d5aa8c53fea255ab9007cde0c2422e07c7d81e39c0584747,
0x6847ac0688d8c9d351d004888a4c3a1171f6078e704b82c8ea1f00702f08808cc,
0x356aae02d379bddb557a480f44a2684760c244ea68b81f1b40781a03f02c05e5f8200440dc070d,
0x991532d59e290d02001f0420d87181d82f0890a09,
0x5a6f43bdabdad97faad8eb2349854e6104a6f69b7a78eb611c0901e8944d2b5323b9ccfa7fd44ab5704ab5f9305885868502e414932d63256ad54803e6f06ad444845c0f8da1f60780b23aa0405e110a,
0xd37b4dba094f1f3032069062415b38b00956bf263195aa9007cde0c2456a28b81f1b43ec0f0164754080bc9]
private def records59 : List Nat := [
0x34ded36f20aa094f1f09cc0c81a418900900922e07c4715900e4b21147,
0x13927df43bc1883e0d0110200470d4d408,
0x4c8a996acf1000f82106c38c0ec220d03010a0a,
0x27276cc7bff4d5ed6db591cea75b7c2ded24c2a73082537aa0536f72482b51f8e0480f44a2682456a64760dce2255ab8248b81f1b47380b08e2b201c0ec0f84458a09cd,
0x9c9db31effd357b5b6d6473a9a815b7c2d727b49346722a068381203d1289a0915a991d837388956ae8b81f1b47380b01d81f08811c9,
0x4de5c06abd85bfaf69262407a25134121171df0fc0b01d81f2de6648,
0x9c8c7bd56f0b5855722c9956eaa05c951f8908b8ef87e0580ec0f84604e5bc9,
0x5159a2e68d9a23679fa04ea351c2329121171f607825e3a87c03eff456bf7512070c,
0x1a2e4f170620f04b8231309c06,
0x68d93ed5159adee327ade69e78ca4f7dd01fbbadc784adceb6b8fa4cfa656a096f64d1965f78ada532d632561c0d42407a2508ead573e9ff512ad5c803e6f0612012ad7e4cad451703e3687d81e02c8ea8108,
0x6995965f42170d42407a121170427388144,
0x1a6de9e301c16011107210ac86,
0x69eb8fa819a764901e84845ce71d781e15af786,
0x67359eb41fdee0992b300c4bc4,
0x88973fa840737c82b22ddce72c5bd70a80c94175c1d893d5c9ab45cb44b1122e3ec0f1ce3af12e0b00f098566228b,
0x6813a7ae3278fa9c997068b7a37688dae1eb81160e8965e995350901e84845c108fb03c738ebc4b87c01c0b02c02220e078e,
0xc7d2e0d46b46ed11b193c6522422e12e1f01601f1162b47,
0x345bd11a0f04b88b5062605,
0xd23bfc4e3274571b1f8d3931f9d7168b81e0970f80b02c02203e22c9,
0xd41c26f138c9d08b82c0461502645,
0x34fbb44bc256d79f4ffa8956aec656fe4a11d5aa9007cde0c09068900908b81f03c7384702288a1589649,
0x36249ab3d4d172d12d7022c4947488d415c9d7231f9e7d3fea255abb195bf9284756aa401f37830c906537a827301a240240248b81f03c7380b08e0451142b09,
0x88973fa840737c82b22ddce72c5bd70a80c941711344a7d9ce08a566f7c5,
0x31f53d74ecd02e79ad72f5c08b0480f42422e3ece71d780e0b00888388a15a0bcb,
0x69f3a2e6817ae5da25a7aeb6b8faa096f778ae66329ae56b8fae269bd413981903483120ad76b7d04ab5f2407a92f73e9ff512ad5e56632b7f2508ead54803e6f06122b5145c0f8da1f60780b06,
0x340bd1b34f5c652480f42422e12e1f00fbde7fa2b47,
0xc9af6251733d4d7234fbc7e75ce8689047d5aed3b2d12a5de81e8912b3194422e078e71d7a0312e8101685803eaccb,
0xd7034de8b0826f1cc5401a56d6fc2402422e07c0382c0225641147,
0x6919940e4158d34580621601101f5644246,
0xb57b5b6d6473a9d6df0b7b4930a9cc01c2824e574deb915c0d7475d0d73e381203d2695a9f399f4ffa8956ae996b192b56fe4a11d5aa9007cde0c242b48b81f1b4078e701685804407c9,
0x3591b57a9356da2a73082537b5b2d7035d08e0480f44a2684760c240b0a05c8294ea70b0d08b81f1b438c1a03f00e0765b82c02205eac8d,
0x1b124d79ea68b9a7deb83689503dae9ce8965e995ae94d42407aad4f9ccfa7fd44ab574cb58c95ab7f2508ead54803e6f061215aa211703e3680f1ce02d0b00888,
0x346c9f6a8acd6f7194d32b2cba6a32656bb06680320e06a1203d091114acc656fe8b8211f6078e710189711408c9,
0x1ad675c8d3690a656503965cd42407a121170427380388e9075640b88,
0x3486b9283d6b34db8b15d6c995aeb9fafc0255d4d757445736c656ff9f4ffa8956af5aa9007cdd6a26a0f44a11d830908b81f1b43ec0f05,
0xd75ae7e82548cca06c656aa401f375bf9284760c2422e07ce701702204cac87,
0xbc91a6b9fa4a11d830908b81f03d03e4745,
0xd6db3a9d3b70b56e7ed2402a069c20255d9d76347a8c91b2d42b4cad412cbef03f5809968c4c64ad3fed6aa897384056ff5ab9f366a1203d1284760c24575e8b81f1b43ece705,
0xd73b6247d9f4f53269cb7f3a2c5b681eb3d4422e368e740f8405660b81313f0f80b4b,
0x1b127a9ae762db769171b43ece740f8260f8a8dfe93212e228c,
0xc7e71f8d7175dce7d3a2d1e71f523b2deff1268d76f5288908b8da1f673a1600f8405660b8aa02627e1f0d,
0x3417f38d62a92b03e850810201c687a1f47,
0xd23b479ff0c145a66d0fb39d0b00b81115404d1d49,
0x31f9c7e35c5d7728b8da1f673a07c1307c058a8c12bfd26425cd,
0xcf3f4f3c64ea947e745fc7e344a8310801114782512c22c7,
0x19e8e9e754ac4a2f67a98b6ebc3af068f38fa91d933e5bdfe24d1a945200d384a8378121171b43ece742c01f0800b8aa0260f80b0c,
0x165aa67a18ce4a7f50ef3f4d021af163a44aaa9aefc62aeeebbd322b6fab3fda4992015034e109025134803421eae023b06038672ba856baf1c2a51aed448a837845c0f8da1f60b007d5982e2a8098a,
0x360409f5249b43ec0f5ce81f04409c7,
0x722a18eaf3b8996a99ebbd390c8adbfb6aaf59eab3fda49a363a3be0c152bc7e12bc9a82a51de09025134802bb5d087ab808ec1848038672ba856baf1c11703e3687d82c01f5660b88,
0x355ed5e7fd1203d1289a24c245c48b8ef9803320e83e02c2fe5bc9,
0xd0c74fee455e6dc4cb1203d1289a24c2422e3be6d0fb39d3006641d07c0585fcb,
0x1febb679f4e4adb6a679d4f30af3c702513423b06aed5200d1261504845c0f8da1f60806002383a0f80b0a,
0xd0c6cb475533a247255534fea1df1699fa6810d7a35de9915b2d59e932402a069cc2094de8c4f2580340b03f1204a26900576a386843d542b5d7dc04760c2422e07c6d0fb05803e0bc7,
0x6919940ebc9af2ea51af4c48aebebb545c0f8da1f60b007c6,
0x5e4a6f641541384e6034482953b4aa097c7782407a2513423b061211703e07b0a02c01e2380b88,
0x165aa67a18ce48ea9fd43bd123f4d021aaa62d3af46bbd322b65ab3d26480540d3984129bdc9062792c01a0581701a1f8901e8944d08ec1848aebe00aed47045c0f8da1f60b00bc6,
0xd3dafc57afbc57b33c6d7aa4a11d830915d7c015da8e08b81f1b43ec1605,
0x197c458b49e4a54ebb373f5f804abdb802bb5aebc702407a2513423b061211703e3687d84,
0xd47b580d766fc55a6405587421284760c4e6843d0908b81f1f703e4745,
0x19f7ead59d4ce437a16edaabdadd7da498904d39c4492cab46b41a856847ac058c95a773d0aad3202ac3a107a2508ec1848272bdd45c0f8da01f0886646,
0xbc94dec82a82709cc0a95f0d08f580d41bc4ee72b319a155a64055860957bfa63e04e1206a5083d1284760c2457ba8b81f1b405c1105,
0x1a8dc7a737a16a486abdf69267f1e2cda3ce91f7929b9a6f6b77905504e13981922b30d2b6b83120af8c12af7d124b18c9dcead1d0b4c8faa07c25bd94c7f8de0d4241346dab41ab4c80ab0e841e89423b061209caf751703e3680b84,
0x6c4a7ae3e9eae4d5a04e5c14c168b7a376b8f24048272841e9171b43ee2600807c03e1601103c26425cc,
0x8f4f3e4d3f6f67d6466a1209a36d984ea73aacef6892595a0c2c3455a22e57cb569901561d083d1284760c241395eea2e07c6d1599320281b87]
private def records60 : List Nat := [
0xd30afe3a2c9924d5f4cac6d37c59b3aacef79f57cf479d23f282d372f2537a825743cc0c81a418901d02c4ee72b3190b0d0a05c8292249655a22e57cb569901561928245683420f44e11d830255efd7ba8b81f1b403e1145,
0x504a6f79879054a11ebe1ac06beb04abdf1627739598c172be5ab4c80ab0e841e89423b061209caf751703e36807c4,
0x3591b57a9356da2a7313aaa09416d37a643c92f9d08f6956cb580d29e381209a0b13b9cacc6281720a5984ea70b0d0892595688b95f2d5a64055864a0915a0d083d1395ee91d8357da8b81f1b40b01105,
0x19ead305b129c9a7ae3e93565c1a2de8dd2407a1209c45c6d0fb8980201f1fb03c26425ca,
0x1abf5164ca2cd49a755afa677bcfabf1a3ce91f94169b97929bd412ba1e60640d20c482bef3a0589dce56632161a140b90524492cab445caf96ad3202ac325048ad049c23b06a056beda12bdd1e91703e3681604,
0x34dcd54ee7e8255f9b193b98b02e57cb569901561d084e57ba3d1284760c2422e07c6d03,
0x22e5f151ed357580d7befc1a8480f5569901561c284a11d830906257ea8b81f03c3ee4745,
0xcf57164d894e4d3d71f49ab409cb83479d16f46ed23f5d0e7c324fff064a0b3b0d0cb580d37296553b51eb192b55a2340b8741203d5683569901561c284a11d830906257ea0957eef222e07c41c840103ee0bc7,
0x1a8d6a95a47f3e188640d27ff831209d8512ac069b94b2a3d63256ab4742d323ea81f096f7f8de2bf904abf7ab4db6350901eab41202ac38509423b06120c4afd5e445c0f8839080207dc6,
0x18b268f3a7dea35ae3e91fe133e190349de6b6b8312044ab014b2847a6e67f763256d0b4c8faa07c25bdfe378350901eaac3252b4185048312bf523b06792bfb905d1703e20e420082030b00b88,
0xd72b5c7d3d71f5713409cb83539cac346ea4c7267c32557b3eecef3061bd3a9a813b0a25ce560354ec2d72259423cfeec64ac340a42e1d15fec82e381203d2695619295a0c28241895fa91d833c95fda2e07c41c840104061607,
0xe98f86842e1a8480f44a1890a57ea4760c2422e07c8143,
0x69ebade6c49e6e7a5a9268bba90673fcfa4bda815b3f9de58c95d912a6de9b9ad76b014b2aa7ad7df87917acad0480ab0d8cb0064d18fa5bdd31f0310903507a852bf52508ec18487911703e4060b8839083ec4748,
0xd5326f567bdb557bed24c2a265b474dc919cc566a060464415e381203d269d658035a0901561c284a11d830906257ea8b81f00e03e0f0fb11c3881109,
0x88ab37ccfe22ddd13ec5bd70a80cd72e505d73b4fbc59339fd1eb5c7f08320695b5c1890580b9f0c53bca25bd57fe095807d65682405586c65803506f11f4b7ba63e0621206a0f50a57ea4a11d83090f222e07c80c171072107d87,
0x19dcebfbb01ec0145c0f90182e20e4206,
0x350ae05602ef53fbd5c354e9bc64557b057fb4932402a069c202520ac69a9a759600d682405587506f1a63e0621206a0f50a57ea4a11d830908b81f00e05c4245,
0x67f7deaa9dc08de322abd82bfda4992015034e6012411cfda6f5c8b026c0bd31f0350901e934eb2b41202ac38509423b06120c4afd58cb0051703e4060b84,
0x67f7deaa9dc08de322abd82bd26480540d3980490473f69bd720901e934eb2b41202ac38509423b06120c4afd58cb00468b0351703e4064184,
0x1aa9c12a6e6bff31214afd48ec1848632c01162c0db03d1703e4060404,
0x58c9a6deb5daa9df8631e4b03c589cfc629de512deab4185048312bf523b069dcec011fac0db0451703e4064744,
0x1a9ce561498e4aaf67ddae64de9d4ec4aa76168ace7ab9356a114828b9ad76ab98b258c91c0901e934ab0c9463068792c0f1639c9d8673f1887ea2373e9de512deab4185048312bf523b069dcec013a2c0db04412b04d1703e406acc4,
0x27dad1b288ed6bb0656f632570360a825609d11b39fe7c314ef2894ee7bd5822f2581e2c1d03f581ac6759600d6824055870a1284760c241895faa2e07c80c3,
0x6923a856531a99e0db658e4a184deedaabdaced26a09c5482bea79a8463a4b37aad56ad342a5acb05facb00480ad06ac3850c4afd5342508ec1870350901e84845c0f82,
0x3470bcc8acd02744ad3d751ad893d2d1e6e1ad813a3b67ec64c99554b914dfd3834d99a51a6d54e097081a547f19cd356381a8480f424088d6514e294d41bc258aa021268df11f4b7a29228263448b9010443ec0f4081c60580709,
0x51599e869a7a0669e78c9ea3f3df740a67e90dac08e9600c852c1b8fa4cfbe39e96f64d131070350901e84811f4524504c689172020887d81e81038c6d48,
0x600a54e9954d0941c0d42407a121170443ec6d1e7c4d03c77c8,
0x19e869e744768198c9e3633df74019290d23ac1fa69cd42407a121172040887d8da4a779e07547bfd89a078c,
0x134a9bf9edc0a2cb20cac84,
0x2f351c340bd73aed53d7193d893d2d1e71b1c98c64d847554b914d9eb91a69a8480f424088d622e404110fb2410741f0da2a303ab45fe81f04c474f,
0x412e1034b096a3f8ce6c21b4a3ea424cfb06df0be39e96f7f893444811f68a714a6a0de0524504c4b154041a2b075172020887d81e81038c0b08,
0x7840d2a3f8ce448a8378149170d10b007c4,
0x665b3f4ea5ba6574c350901e854c4834121171f605c6d01681e08ef3c8,
0x661ba6ad82a65e597b0ac9c1350901e848679170443ec0b8da02d03c11c8,
0x34cacb2f169d552e4536720ac5abc2585b6148246a1203d090223594538a53506f029228263448b9010443ec0f41d1b405a4709,
0x3ae5213dcca074edd6628b2650745ab4f6d85b3c69a83d090d16f08b8221f605c0e8da02d23a0789,
0xeb9485847281a5df554b914d9c69b618d85f613d83a961a83d09008088d6514e2948a48a098d122e404110fb03d0207187,
0x75ca42c23940cd41e84845c0501711d20cac86,
0xaed580d40b1b1a5dec64d86b554d80e446caf20c91a6d21a0911d614dc03d0902208fad60a48a098d122e404110fb03d38e07c7,
0x1d72909ee6503a76eb317f7d164cb320d09483b12a7b4703507a1237814a78d45c110fb0d103c4746,
0xc5a75a9d6575749d0b709617d85a620f9506f02902561cd86e8a098d122e404110fb03d38e0b47,
0x1a67e4e23a58032b0852c21a6aed28fa4cf7c2f8e7a5bd9346c3bb0dcd42407a12047d14914131a245c808221f607a71c6,
0x1b0869abb4a3e933df0be39e96f64d1b0bec39350901e84811f4524504c4b37ab0cc1068ac3d45c808221f607a0786,
0x3470d1b2f33b5409a8234f5c653624f4b520d40b4e0aec6956033d9d84bae47d484b7bfc49a2977c98c64d55361ab90f2469a09585351fd87fbd5866aa25961e8a5453a286a1203d09008098294b44223588b9010443ec0f45,
0xbfbe4a41c380908b81702c04c10c5,
0x3265553173d86ae4088d658828b9010443ec0b80f9b423a4189,
0x3621c5aa7a6d366d122e05c0b08e90820e0e87,
0x3ed54070b258240203e3448b81701f0580ec5,
0xd88f622c69a2458928b9010443ec0b80f82c3684749,
0x16af67d9a18eb43af3596aaf7b65523aa547da49ae04d3121500c0d0702407a120101f1a245c1101e01f0591341d1b403811ca,
0x2d5ed0c75a1aa838020d122e0780e8da43f9aa198323512dc718b,
0x64eb801881f04e71c4,
0x144768bd6e968e1ade554b1455279a79fa04e9e73df740a78e7b1b08e4c88aaa98b9dc8a6ce415e1398b13448041a2111acb1041245c808221f64b207c1628f7fb1341d1b4238070e,
0xaa545e9e2e0c42002312c9c05,
0x2f351c340ba23b62ad117193c6527bee814f1cf63611cff34fac99115553173b914d9c82b16af09cc1a8480f424344223596208248b9010443ec9640fbfd0746d08e01d0f8118d,
0xbcd470d02e88ed8ab445c64f1949efba0523326555224088d64448b9010443ec07d72bfd0b00741339c01e100d,
0x67d943be2e5a464648d97c6c92c599fe69f5af3d96f6bfac4a18f1500c0d2c575523a1c0d42407a120101f1a2b1041245c808221f64b207c162e57fa0e8da11c03a718e,
0x1e100cb146e0b16ec5304ac4b122a0de3f8933e4d18fa5bdb4b9eb125172020887d81701f0586d08,
0x1a09f7a5523a38a0f01d1b587e7186,
0xd33f5811d2c019628dc162fc15f62ed893cf09008345620a2e404110fb02e03e0b07,
0xbcd4709f6a88ed55362ae49445f8d5aceb9484a074edd6628b41c7a6d367194c6cb622c69ba00c809521bc211d2c0186a0f42408823eb59506f062510cf58c28b9010443ec0b80f83a04c7789,
0xd3667a6d88b1a68906258c28b9010443ec0b80f83a0844749,
0xbcd4709f6a88ed55362ae49445f8d3fcd3eb194c6cb171e80321a8480f42235862510cf58c24a2a970090083448b9010443ec0b80f83a3be08c9,
0x67d943bc188440780e8320470ccd408]
private def records61 : List Nat := [
0x1a466503a76ec69b19d96f6854e1012b1963ab8094b18c480407c68ac41a8378b185172020887d81701f0740988,
0x2f351c27daa23b62ad117194e814f1cf63611a5df3fcd3eb554c5cee45367cc482a092a9632d8a30c7c5ab6358e06a1203d09008344223596209894433d630a2e404110fb02e03e0e87,
0x5e6a384fb54476aa9b15724a22fc6ad675ca425038ca6365a76f40192b31b11634da435160488e9600cf6ac29b146e085ae44b2c6d67a88312c613507a120101307c6884411f5ac45c808221f605c07c6,
0x1a9f6b457c22d3aca6b53c4854030341204c1f12c041a245c110fb02e07611c6,
0x1a9f6b457c22d3aca6b53c4aae93b32e12c7104ac3985ae44b0480404c1f1a2a837845c110fb02e03c0ec6,
0xc9d62fc29057d8434d5da51f499ef85f1cf4b7b2689a8480f424020d158e68b9020443ec0f01701e04e0b09,
0x1a656597a966c757229b3e6241504a9ed863e2d51c0d42407a121a2de278db1cd172040887d81e02e03c09c8,
0xf0809585b618989506f1639a2e0887d81701e04c0b47,
0x2067090a025610d3db4d5da51f499f621be17c73d2dec9a363cd8ef3c6d8df506f06a1203d09023ed8828b9010443ec0b85,
0xd8bf057a587142203c38c6d45,
0xd3fad5ed89f5a18e0480f4242591d020d122e078718331b46a21083616e0dd0fcb,
0x13da69756af6acfb1fd26af3534c4ac691500c0d0702407a1212c8e9546587cb1f41068917044078718c002c03c11c8,
0xc64e9d0e814f19a54dfc993fcc012ccd29f567d83e9a0e0480f424088aa58fb4d9f316408d1620a580d020d10b163dda52f9a2e404110fb02c03c1623ac3e08477cb,
0x15dab01a136327a2553a1a22e7f9a7d74080290da6bc8e962c831c0d42407a12047d3a12c552c7d041a2b2046806ac7bb106aa96b04445c808221f60580782c04087c108a,
0x2d5ea047588d35e4740528b2644a41d6428e02435896474cb0f963e820d159023403563dd8828b9010443ec0b00f0580810f89,
0x5abd408eb11459322520e1c048041a245c0f01d0640cc6d0234292dc10ca,
0x576ac0684d8c9da1f4e867f9a7d6c89d029e334a9bf932751802827ad0ec87aaa69cda6cea0e63841c0d42407a120446b0584b23a551961f2c7d041a2b2046806ac7bb105172020887d81302c03c1608,
0x6505a40d2d729bf9ee64caaa69b3a734f4da7b6c899d4600a09eb431c0d41e848111ac1612c8e9546587cb1f41068a78db2046806ac7bb105172020887d81601e23b0fc8,
0x3282d20696b94dfcf726a0f42422e0280b00f11d20cac87,
0x1902a739586acfacf600932c8faaa69b3a734f4da7b4702407a1207c111ac160684b2c7d06ac7bb1041068a78db235172020887d81601e23a1088,
0xd33764491d014a644a41d648cbe7646825645d9022435896474cb0d03e58fa0d58f7620820d122e404110fb0260580787,
0x699bb2248e80a5320d09483b12121961f1a245c1f81e180074190da0268c610ca,
0xd21282eb93d89a83d0908b81601f23ab285,
0x3265553173d846e4088d658fa0d58f7620820d122e404110fb01f5964187,
0x35a1d9132f9c0521a592a4a41d89090964740832c3e3448b83f03c38c600da02605810c9,
0x69b3b264f4db25c584b01ab1ec10689172020887d81601f0844748,
0x15dab01a136327a25688b4e87409fe69e39329f59ec6aa98b9ec9972070350901e848111ac3a12c552c7d06ac7bb1041068812b275172020887d81601f0844188,
0x1a7f68616af6825ab3ec7faf35264d2c691500ce629b3b27c12b276c9bb24c702407a120b236b0584b23a551961a07cb1f41ab1eec41041a245c808221f604c0b06,
0x69fda185abda096acfb1fd264d2c691500c1c0901e8482c8d2c8e954b1f410689170440787183316e08411c8,
0x34f1a742694ff34dfd3ea977d403554b914d9f30381a8480f424088d60b0962a808511651ab4cb0d03e3440d58f7620a2e404110fb02d0841607,
0x1941e9034b5ca6fec234bbeaa97229b33d3412b294d41e848111ac1612c06ac7b041a245c808221f605a1086,
0xcbeb414d9121a592b89594ead59422435896474aa32c340f963e83563dd882083448b9010443ec0985,
0x69af239324d240ab3c901e84845c1102104687d0a06,
0xd93b648a020887d81622e0844747,
0x15dab01a136327687d3a1d029e334a9bf9fe64ca7d600a09eb43b21eaa9722c9fa6cf9804acadb29e18f8b56ca9b1f5548e92c1601ab1eec411c0d42407a12010688446b1172020887d84,
0x3cc431f4d9bc920a824383448b8838270744705,
0x31a6cf134d9d3da7a6d96316a890d122e08807083a6104e0e87,
0xd68327259659820d122e0880b00e1074c209c7,
0xd357624df00d2586a1203d090083448b82202c0380ec5,
0x634db11c12e129ab032f8ad041a350901e848b2dd1704405807083a5904c71c8,
0x31a6d88e2422e05841c1d01f05c4747,
0x3626d8fa8a5853c202565dda5cf0202634565bd9728b82202c03841d2c82603e0b89,
0x1e1012b28e9ed9d46c9b9e2e847b1f596a6cfc6b00681607e1f2a0550106891707e0880b24390727e9841303a38c0bcc,
0xd35765edf165fd97365bd96b50539b92391426aed580cefb421396579a8480f424088d622e4041103,
0x62d5e134ca81f0de0d4241a20d120049f81209ca107a45c1141d1f703c0b86,
0x19f15ecf94ce863a48eabd49a407f1e2cd9d467f735090121b66587cab0e2d568a841e89c45c0e8fb81e3001903e03c080acc99027368038e,
0xcf57164d894e4d3d71f49ab2e0aa4f3517f46f9203d0908b83f02c02cfd8202b32642589,
0x3588a2c990460741901e0666a06607,
0x67c57b3e533a18e923aaf526902cc9b26e2cdb316751de8d4241b68e9540681045052131961a07c68a88bb31e8f3a47e505a78cd2a704441920c7229b316398049f80d120122815a107a9df49c6b0e8b30ecc145c8081d1f703c0446,
0x92958531f2ccd7e33fbd997445d98f479d23f4f1ca0a695382e453668a2a82c0a474035661d02a6a12008098d1088d60c906730093f01a2416608904e5083d4efa8b90103a3ee0785,
0xd2935811c4a64d4c7cb326a1201a2403241824139420f48b8229f736aeb85,
0x348eff1570d0cb4faf55ba2c9917f08c1601103a0580f032010048660b,
0x3409bcd663d1be8b83f02c038059599320802589,
0x63f3ae463290d120049f81211704503e2644,
0x784a82cb1a735c80d120049f8121170450741044,
0xc7d2e0d3d74089203d0908b81601f15afd85,
0x19f169fb7b3e863aaf526902cc98b36c9b9d45961a24a3a8384350901f034481b6a22e3adeaa35a21ecd9b127ab93568b98b26b8f1920c452c29049f81204cb356ccd552cd3b35ecc19df6841e89c6b010689172020747dd5993238c0988,
0x19f169fb7b3e8639d4596aaf6b3b49a40350901207c6889c6da841e91703a3eeacc9900e0c81f0089b4084664c,
0x3166bf8f6159bb48fca0a69538316ad96366def551ad10f66cd8926acf5745cc5935c7aa91d020220c906229614824fc09026345445d9a766bcefb420f44e35966ad99b660a2e4040e8fbab32647187,
0x6a0e1378b1441a0d120049f81211704503e71c4,
0x34d9d3822c1a5fc4a0a22730093f01a2416608904e4efa8b90103a3eeb905,
0x34e09a5658d23f48e888093f0324196608913bed9c68b90103a3ee0905,
0x1a704d2a6cdfbbae8ecdfa3cece5b386ccd9df4441920ce60127e034482cc1121172020747dc4,
0x3bd45cf3fba65b445d9a756192847090aa020d122e0fc0e8201f61060595993238c07c4c03c058070f]
private def records62 : List Nat := [
0x69c98c9eb97a05d5279acc7a2fe8dfa22d32d8b9e14b3a44823954041a245c1f81d0403ec20c0b2b32647180f8980780b0e,
0x69ebb128179ea5e6a7fe8df8fa88ba7669cb4cb69f58b262e740f688312ceb452cd5b0a4d42404c6b0127e2cd72508ea436ce71e847d1920cb3044855010689172020740595993238c07c8,
0x34f5d891f4f572e1aa4f3517f46f9203d0908b83f04002cf79383f65462589,
0xd3d71f47e72dfd722741203d06890024fc0908b822bde7ec2645,
0xd9df445d3968b83f04002cf79383f613003c9,
0x64d754acefa2fd1707e080059ef2707ec2588,
0xa28295173269c9ae33d3809812ea885,
0xa294fbe653d4d8967bd3d71f4b8746cd9eb679d9e340cc59281ed10480f426344d62416608908b90104002cacc9907c03c0b49,
0xa294fbe653d4d8967bc5931f8c7e74f5c7d2e0d1b3445d9e2480f4263449051e7060908b822ab304a1f0160977ecf789,
0x176a88ddea7f74cb688b3a1f0d32ac396becfb350901e8942384855010689170450747d841ab304a7180f02c12efd8c,
0x2ed572e7d959bdf3682285,
0x31f9c7e3193d9ff0a503340a8313ec77d5982503cfdc7,
0xd9fb663da0367cd9daaa020d135966b91d486d9ce3d08fa3251e70659822422e4040e80b2b304a7187,
0x614ad16b418676a5945332e12a0de2b53b801a1c04c1f1a20d120049f8122cd745c1141d1f63be71c6,
0xd9db67cb3d282d23f681d3c6093f166baa968291d4868f423e8c906091673d982083448b90103a02cb105,
0x778a8058e129b3b2c798049f80d1201211704507441c4,
0x4d2a706d07112d09b305172020740584,
0x1a78e8cf3482c02202eb084,
0xd3ff1f265b2dfb71a81e98966baa968291c08345c2541bc06890024fc0908b82283a3ec20d5982e03e0b49,
0x6c4b3667aba05d5279a8bda3862c9ae5e895a22d32d8884845c1f81d0403ec20c3e01756607c4c02c546e70e,
0xd0c2cb557bed24dbd4290cec5cf688c9a3687d9aa381203e35966b9289a474aa5a0a47521a3d08fb6738214dfda1b6858c9065a122222999709506f01a024fc241660890263448b90103a05c07c5,
0x6a5b867614a6574c7c26591c0d42407a1f1a22504845c0e8201f63be0b81383c03c0b0a,
0x1a656597a966d15b44d14ccb84a837835090131a20d120049f8b35c9423a90db39c7a11f464832cc1121172020740b84,
0x19ea69ffb123ea72eb83a76532da7d4d42407a688942384845c1141d0830f807816bde4e0e70a,
0x1a5d4f693f4ed1949acc98b2503da76d9ea20901e834480944d0488e954b4148e041a245c1141d1f6106acc1e06603c0b4a,
0xd0c355eef50a579e9354e72b0d67a381203d1289a0911d2a80832c3e3448b81d1f63be718c003c058e749,
0xcf56a958945ed3975c1c5935cbd12b445a65b4fac4568eda366a1203d59ae4a090aa5a0a47020cb0f8d122e08a0e8fb08302eacc4c180078078b,
0x62c9a2569cba22ed114cb622b4744823954041a245c1f81d0403ec20ce3017566260c003c03e0b0e,
0xd893d4d3d74ffd02f1f1e6b4ecd396996d3eb164b71a81eb3d44189690da3e8a0d0291d168bd37f686da17684aa968292847521b673d9ae6a1203d020263442208fad6024fc0c90659822422e4040e83,
0x6a0e1378cc81ab912cb48c120d1f8482cc112010131a245c8082,
0x3c202599068fc240245c826541bc03496020d122e0761143,
0x6b3bc4a84270540d2c73e12c291e848b904c8587ca83780692c041a2b49d1703b04c1604,
0x19e369ed8ce712122e4133780692c041a2b49d1703b23a3944,
0x1b10c9ca7b6c739e37780692c041a2b49c12b4a51703b04c0784,
0x346c9f6a88ed6bb5bdd819f0c561ad6b3ae521281c6531b2d3b7a00c9598d21a8b11d2c33c4e510c64ad1a6fb5705893a15a5a1a5a56095a526a0f4245a4b0b0f80d25808345693a2e0760983,
0x1ad0684272c7393aa3fb4bed2706ae44b07a12010131a245c0ec2,
0xd83f53ec9d42698481a82445ab698b443d22e08807813bcf89a71c7,
0x30a583e245083d22e088079e781d89a77c7,
0x179f6933fe92690070122841e91704403c109ba81d73a6648,
0xd0c3559d61bd5a631d2a808344064b04722e058718ef0720cc6d47,
0x6a69b4e596ab916b4dc8e032d35b4ce84b4a995d32655a60f9e7c2659e68d42407a120101f22d5b4c5a245c1100f02705c0b06,
0x34d3cc366a1203d0908b82201e05d1d05,
0x34cacb2f169da7b69d9a8480f42445ab698b448b82201e04e0b85,
0xcff34fa9a8480f4245a628b82107c01ce705,
0x1a0a6cabb4c5170440841903e03c08d0a08,
0x6b01a8f684802d438b4ed41b1f618fad7514631548e8521701ab4fe2d51c07a0404c68ad25b4c51704403c09c4,
0x1171f0ab474cab0e84270d42407a122d25b4c51701e0847dc4,
0x3c2540096f161c8a48a5a86265a8b6a3c74aa020d122e088078211c68501187,
0x114a5f1452d2ad0e953ab3d34032d492407a12010131a245c1100f04238d0a06,
0x454b4df84d32983a80127c39ade2c3914914b1f600409ed4b1c0d42407a12010131a2b516d4745c1100f39d0847186,
0x8a9c25a6e096994c1d3db503e1cd58f3bc0356a6da8e6a1203d0913c6da8a8b82201e73a1085,
0x6c43b1e6d4545c1100f0433ec0b86,
0x2ff1d67b63ea28340a40d5aa238020260f8d141d6a78908b82201e73a7d85,
0x1452a3d1485cac06c43a109cb54ed4f1e84c68ad25b5151704403ce744,
0xd35f644d89f42fcea267291d58886989264811b2c3e1288b41c2447408345698a2e086718c003c3680447,
0x6ab756ac2b2269af9f5e827b55ec7d659145523a1a0520688e459320d2d512520ec48480404c1f1a2b4c5b6b5551704403c10c4,
0x33fcb192b53eb5bfdab36aa9a8480f4245a4b698a2e0880783,
0xda87651c013a8b2c8a6f51d0d02903438020260f8d15a83568cfef698b192b6856ad8f4245a4a8b82204275e0bc5,
0x534ab3c0ca0a6d438037a8e8702401068ad41ab467f7b4c58c95b42b56c7a122d2545c110213af0787186,
0x35845c74cfd216474b00658a3705abfcf45a75aeda82c64ad568da4b698e856ad8f4245aba8b82204275e0f05,
0x699fe7ab03122e3a42c8e9610c84473a7d81702608c7788,
0x6bcff687c68ad3195b421e848b4951701f73a7d8ef9b40586648,
0xd84f3ed313598a2d6b2f343822e03ee74fb02e04c118ef9b40e00b0b,
0x686365a9fdf692645ab314084fd3b59c901f2d31b5058c95b421ead254d23ab8048041a245c07c211f605c098231df3681c0a]
private def records63 : List Nat := [
0x69fda18cfd365ad65f69264cad69dea3ab8134b58c348ce6a3f452d61b5767f7ab44900404c1f1a2b4c6d4163256d0ad5b1e848b49517044084ebc4,
0xd3fb4319fa6cb5acbed24c995ad29a5ac751f8a48a5a87000e0480983e345698da82c64ada15ab63d091692a2e088108321b408c7d87,
0x6ac3a109c1e91704275c7dc4,
0xd6bb169a296b2c6722a0181a5ada263456a0b192b6856ad8f4245a4b6b7dad68b8220420c86d05,
0x6d63032a3f14a14452ac3b1f4c4b5c63a0404c68ad4163256d0ad5b1e848b496d6fb5ad170440847184,
0xdac60658a3700356b9dadf6b5da832b319a15ab63d091692a2e0881083,
0x5fe3b1f6b3d450681481ab58c701e8101307c838948b56d3168834c4ad75121170443ece744,
0x1aacec256ac89a6be861a09ed57b1f596450681484c1f2d3195b42b56c7ab49434c493245a0e23894b5d4488e8106891704438c0bc4,
0x68d93ed511dad76b7bb033e18ac35ad675c8d369004a503e129dba22a0acc6c43de0d49598cd0ad250d3124c91683a365192329d0290b1ea2d5b4c5a223894b5d6d5b12222b5dd170443ec0b84,
0xdaf20d22e0880bc3,
0x1272d7bb10ed7d8b56d7568ad3145c1102,
0xd5a3a15adf6618f5692c5abc2541bc024fc068905afe245a62d122e05c7dc3,
0x368efb462433adc691d6a0d21ac64ad670e84380f43e5a4b66b8c90645ab698a2999709506f0093f01a2416bf890263456c0a2e05c07c3,
0x368ad4b2475a83486b192b0f5692d9ae3241916ada628a665c2541bc024fc068905afe24098d15b036c1a2e05c8103,
0x6c5fa9eea5b9388e962923b4579e7c265994c526902a598676b7fb616d83b60514cca2d5e12a0de0703507a0404c1f1a2b35ed310d120049f8b5fc4845c0b82,
0x1a5d5263da5fe36e34fd3312b3db4753425132d23a90d1c0901eacd7b4c464832d7f1223a5501a0418c172d2545052131961a2d871f1a245c7d82,
0x3644d3376111d668a6516a929074be7667dadf413d5a33b99396c4b2c8a2a91d0d0290b80d5b0e320241a418fc2416bfda636928f826020d10908b81,
0xd446897380856874d78460e02081e04038d0a07,
0xb97351eaec7dd0203c08121c5,
0xd353421210646b2100c9884c424e1f790c08c3,
0xbfbe0d3f8f6c6bc5e2585584854b6db234d1cc436c79381a6249941c47129881647dc21a040781005,
0xbfbf270340b0cc1de18471c5,
0x4687f7ee27e8dced44ab43b654dea09cf97a6be6478bc4a10ec2ac242a5a696da68e841b64662127034c493245a0e23894c40b23ee10c1d03c90b2186,
0x1b326e2658687f7dfa34f766478ac2ac2420d1162c8160e43307781d03c0fc0948,
0x3664dc4cb19808c0e81e1806a05fc7,
0x68699d4f301f03f0169a65f84,
0x2fef8d0fd1db360b0cc1de08c0e81e17f184d409,
0xbfbf570d1014bc56cf9640b0cc1de08c0e81e07e2fe3089,
0x699fe7aae1a132058660230820486046,
0xd33fcf664294e473ebdc4cb5b476d0db3a6f556755bdb333beb5951edb2ea04c0f6c99381a6249922d0711c4a6207dc2183a4080f05,
0x6427f7e99f0d13223b9e058390cc1de05c0986,
0x2811dc4cb7389eed4473278961561210689922c47164390cc1de0741f8c003e0800949,
0x6815a10f7d082949b6a540452ae1cca2d5b69f268f9f096f49c83834c488e25310b694fb8430740790207e3000b88,
0x2f155fab80b2d430c753b0a60b44ad17b46eaa52e0c9ab1f499f396cee72b1efb4f3d09b502b97340acf3abb509065b23a0040325293931bd2ccd567570db522664831229600a4740343f5b564e069892648b41c47129885b4a591f70860e80f2040fc6007,
0xdb4f570d00b0721983bc6045,
0x596abf68633e5de2992c2ac2420d132458b21c8660ef1800741f01f064080094a,
0x6815a10f7d082949b6c5408e91493b328b563eb69e5bd0d08eb6951295b269666ad16b2dadb6bc9483b12c409c3ee10c1d01e4080b86,
0xce5af14fbac7bd5fb3a9e60cb50c272556755bdb62266488a475600a40d0fd6d9cee72b358895b5b6d28689922c475b5e4a41d896204e1647dc2183a03c8105,
0x5e263deafd2c8230700e40f9b28401845f88,
0x3326f4811d0c3579b2caa1647783918007471a6a86438a5fc9,
0x19cb67ddb6de753cc0230700e40f9b284019c5f88,
0x672df1282da88f0244b9c2c8230701040fa1e84019c7108,
0xdb73715b7b6dd91c778230700e46001d03e38d355b2c3d080338d,
0x1b346e273b702449549dd7c69d1e2c9a6fe895a2f73ea6d68b79c8e7299cad14b6fe915a824a3392ab737aab3458c8a6879e2393234a91ffe05c548b2058660ef0463000e90283e1a0718110582105004c0245061012,
0x2895b436dcdc48b02c3307782318007471a6a83c1845fcb,
0x5cedaa65122c81f4d32fc7104,
0x3e2568762fed96e1ce474dabc8a03916e09bd48acf4f4d0d5669922c4773d5049462e1640b0cc1de08c6001d20507c340e302252a160841401300911,
0x2f25686e46d957e8460e01c81f1c62110a1a843f9a65f8b,
0x1502a2345112e72d9bb6e6e2b724de3e5e9af991e2f12c2ac242b71e719a3d641504ac48fce0cd729eb3df69ab9ed6815a10903524ecca2d5a426908fada7be3f896f64d1172db50d1324588eb6bc9483b12c409c2c8fb8430740784,
0x1a6865f3322dbdb6a5400d13223adaf448160e43307781d03e3883388,
0x6909d081881f04e8144,
0x3559db636dcaa96e6a808a5b4b6e7c9d9945aa1a2648b11d6e5dc56d792907625881387dc2183a2fe09c5,
0x1aacedb1b6e554b7344c72114792da5160521701ab69edd1b88344c91623adaf2520ec4b10270fb8430745fc4,
0x1a62e561b6c4e45523ab6eedcd72114792da5160521701a0d13245adaf2520ec4b102707cb74cfb8430740bc4,
0xd3176d89c8aa4756dddb9aa02296d2db9f276656d3f356ea8f96e9db961a2648b5b5e4a41d896204e1f70860e83,
0x178ac290aab337aafddb1404b2e493b320d1324588e1f216b6bcb2058390cc1de07609c6,
0x178ac290aab3abf4de5036cb912c1481ab69edd91f216b75edaf239164c8342520ec489cc40b23ee10c2,
0x2f15852155fb559a806f5c9b60a50b5b4f6d78a89922c470205902c076098cc1de3883907,
0x468996e1699553dda5e664b0ab0a39eddd448544c916238b20580ec131983bc7106,
0x33252f3614cab4c4ccb3cd3e760d2596ef91c2a2648b1640b01d8263307785,
0x3a65086a520f4c4be1cd5c00d1396eda7d881f704c118380723be71c7,
0x1a0b672d500c8b929518ce520909e2b4b4cacc79e7c2ddb4d13e0439c4492cb78ede1271164c854b08d4c4284a41cb23ee0ec1319804a0b86,
0xda54a8cbe664241416c853edbc56ddd5faa042d720d0295bcb42585483dbb69a27d88021ce224965bc76f09388b2642a1647dc1d8263300945,
0x1b6ed4085ae41a052e68e4a626ab7b79c104b2de3b785164c854270fb83b04c6604]
private def records64 : List Nat := [
0x2f14e5ac7bcfbf3eea813a9964338bf03e0d0d945,
0x24727d511d3fbe250cf3b0dbb72024d88021ce2246f1647dccc8460e0710204d218405c9,
0x6abda1090272ddb90126c40fb9999a88644,
0xcbe664533f6ded8d6f79bdb62800842d72258340a40d1396f49f7076098230700480bc7,
0x76c042164b3dab80dea5c6defa109023ac6a67f9e9966df1272ddb90126b7a7103ee0ec130460e00906,
0x74c7c2e00689cb76cd424310a10fba193be71c4,
0x74c7c3da1a09cb76cd424310a10fb9994326044,
0xdbd6725c9db467290485e25337491d604773d298dbea0d259b66603e42d6fb9bd6f7d086a520f6f99396edc80935bd3881647dc1d82608c1c05,
0x3b60f89642c6f5beb6fbdbde7dc1d9993be8645,
0x118a7ffb02867b63eb23db1404481085ae44b0801a0521701a1fa599be2621c9a9a3a51e96ba41ec6082dfb4fa58b7e49cb76e4049ade9c40fb83b04c1184,
0xf6df81c9174dbd6a07380842d72258340a40d5f14d1d2d7483d8c105bf6900181a5bfa934816f4939885bb6591f70760983,
0x3327f50a557b591a7c4e5bb72024d882246f6d83e1647dccc97e38877c5,
0x34d0cbe6064b00b0410243bd0f85,
0x2f152674c1fe09073599547e291396edc80937f5881647dc1399903a3445,
0xdb7aa008207c7102307087a3387,
0x1a4be9834839ab81732a8fc52272ddb90126c40fb8273323444,
0x36f6ed89649d2c2803e4e5b725c136ff9f7076664bf04602e7787,
0xdc09652e3700a7d705d376f25b1e8252db48ad347505f132cc9461058d483d212a00689002520abf1db1c96f5dc97048f9984816eda4c4e6216ff9f7076860cc97e0380b87,
0x4c8b81ee03962e014b01ab83434483b6272ddbb1a90790126c40e4b7aee4b826dff1f3303ee0ed0c1992fc0706,
0x1322e07b80e58032e01272c6a41c7c3ee860cc8ce2fc7106,
0xcc94bac289f4cb32758a20d259708ff57079396edc8093621725c136ff9647dc1da183325f85,
0xcc90a7f54bad2e29f5bb72024d881647dccc81e9f277c5,
0x1b81cc84b2e0393a58032e159967da1a216132e13b92e0927310b7fec6a41cfb83b4306644,
0x3e27e10a52a74a7da49027c9a73d9949d628835722596f5ed9980f86f1c90b556755bd5c8b2642a5c2f483d8c4e6216eddbfe591f70768603,
0x2904854a8bc464585416d3173ed9c957edbd6a05c951fda5a673cf87344e5bb66a121420a89922c3e6610b55d6ffa6988224965beb70c9647dc1d9983be0b85,
0x6951482d290a5f3788c8b0a82da62e5619f6ce4abf6deb502e414ae1b4492cb7d534272ddb24310a12e19151324587ccc216abadff2c8fb83b33077c4,
0x3325616155666f27bbb62249649c475c3a3e42d5722c990a84e5bfe591f70766603,
0x14b36c1324e858deb92dfbb7dedefb826e1fb866dff3ee0ec2,
0xcb334c79396ed9a848621421f7432eb83,
0x1a48e531d085c272ddb9012635310a10fb9994328144,
0x6ae1b896e23b884fb99907c8644,
0xe4d4a4cb320611c0b0ef022048eb85,
0x699fe7a909172ae1b8a6907082e27272e2103258238fb9993bc0f84,
0xd33fcf52122e0192c11c0b0ef2180488145,
0xc027e258bf5a1aa88a49d704e21710818080997159647dccc9de87e09c5,
0x19c8fc4a09ec5fad0d145523a1481ae7a99fb8bee03272e210325823810132e2b2c8fb9993bc0904,
0x1992863abcd96b88b20745fcda4d53001f06,
0x19f5e723453b68ce5209084c65ae2a48e53106954b8cedf7b7beb01f2e21042e2b2724035284a41ee3149b10b76cfb9993bc30c4,
0xf894cddc5f71af3c0d2a9411dc676fbdbdf58520f7188f859182171591d2c0184e5c42591f73327783,
0xef5719d0c2cb2a91d0f8085beb713dbef6f7dc4371b9f73328643,
0x1a5c6659f6868272ddb901264fae37c40fb9990386044,
0x1b7ad14392c7ded9200d2949ab86909b82696ba68f26be1f0082c6a41ee391f33065ae3ba185548eb7aaaf6144993eb8deddb27240c42e213ee664da9c638a0b86,
0x36f5a287258fbdb2401a5293934b335708a42e5c7b980f8cb50c2aa475bd5c421058d483dc7355ea4c9f5bb64e48171dc2971be207dccc9b538c7145,
0x2f14e473a8d8d33ebbc8a039181191057f6c900694a4e4d2ccd5c22c0a42e5c421058d483dc72cb5c5b61bd55ea4c9f5bb64e480085c770a5c6f881647dccc9b53880bc5,
0x5e29c8e751b1a67d745140c08c882bfb648034a526ae1a426e09a5ae9a3c9af87c2e41b8996db010b88420b1a907b8e4deaaf5264faddb27240b8ee14b8df102c8fb99936a7104,
0xd2e332cdc00d5c7f721c284e5bb72024c9f5c6f881f73326d43,
0x9c9db5bd6902281a547b4a4b59570b9db980f9710dc8b933e14b6dc13484d2d74d1df010520f635c726f557a9327d71bdbb64e481881647dccc82e0385f85,
0x19cfe13b9f5fb6480348c86949a63fc6452ae1c9140041cb955256b8cee265ae47aaf6ddbb886404993eb917267c2e0f6b10b826909a92696b6dae159966e375da96da68ef8272907082c6b8e4fb99905c0704,
0x178ac69fc1200d2949452ae15001072e55495ae33b8996b887267c2e0f6ae159966e09a42696b5da96da68ef8272907082c6b8e69fd993fab926e45901264fae37c42ddb2c8fb99905c5fc4,
0xc5d2a07e0902281a547b4a4b59570b9da3e5c966f53fb327f5724d213704d2db4b5d347935f0f81396eddc432024c9f5c6f8804163520f71cdc8a591f73320b83,
0x514502b43ab3e2e9f13f048034a527269666ae1b8047c272ddbb886404fae37c4020b1a907b8e6e450685c14ae4d2c8fb99903a5f84,
0x2a0505a8a191634d59ef1789f82401a5293934b33570f38084efad62a92b5c677132d727d3fb327f44e5bb7710c809327d71be201058d483dc737228342e0a4345c9a591f73320743,
0xd3474b6cc420b0110820492185,
0xbc5391cea33ebd8d2f2280e43973db2401a5293934b33570820aa4ad719dc4cb5c437228342e0a42c0d1726d57b728a4c9f5c6f6edc81882ed729d20f6304171c938591f73325fc3,
0x7b6480e40d2deba52514c9aa3d9665acab85cedcc07cb956e5337aabdb94452172e4db916907b1820b8e53eb8dd269009cc42ddbb884b23ee6642,
0x74c240d4b73e909a625f0e685c27310b76c544c916b95cfb8240388144,
0x39352932cc9382a5cae7dc12082044eb85,
0x184ee73fb347c64528f504b32831f848294fa7ad3e4d281593ac51b4a3ea6279e96f79a06954c92e33b89cb91f04c042ad1ab8690fb96710b76ee21b68eab34c85445ae575dae53272e5b3ee090410223680706,
0x7329c8ff078a7519f5ed9bc42e21152e5765ae22c8fbb673000746797f04e0f08,
0x7c4a54ff048332452e5f4f93493ac51b4a989e7b9a06954b8cc7c13010c42ddbb886ab7b68eab34c85427116b95cb23ee090411b403a0fc6,
0xd203716d213570dcc3425cba4e5c422a26572bdcb67dc120820446d05,
0x3484d3134273572c8b84e0a89922d72b9f70488143,
0xbe776dcdc428b5caf711f7301354da9c52fe7787,
0x178a7519c8e7d7b66f32b0120a3d694f8d66d2d339e7c01a852e0a3fe9014f934b99f24b899672e47c13010ab46ae1b98ee5b5dae53c42ddbb886ab7b996da3aacd321509c45ae572c8fb8241040884]
private def records65 : List Nat := [
0x1b7d68ff15132b95c20b9a4fb82410477c4,
0xdb4f473835275b73735dc43e021570dc46105cd3559db464e5c422a2648b5caf7329f70482083,
0x1dea861b8ce3a55196074718e297f3013546,
0xd47fa65312f8734291396ed8a89922d72b9a8486214258d7369f70483443,
0x2f14e473a8cfaf6cdb2d55ba2c2a26572b9383e474085bea47229738899570dc47635cdb732dc42591f70486003,
0x1a6279aab868b9cc9c1513245ae573ee0902,
0x6827552951b7d534b4b9e480104527238ce642132ae1d0b4c7c09ca10d4242ddbc42e23a41ee2178ab31ab9321a116152c2b9d6e572c8fb9810c877c4,
0xcc94bcd60470a89922d615ceb575caf32accb234138591f73027783,
0x18eae77b7d6e79042ae1d0b4c7c068272ddbb884d424310a12e23a41ee753ee6042,
0x1d31f0d085c272ddb35090c4284a41ee753ee8142,
0x1a09e7234529518ce5209084cb887cb9ef4c7c28435090b76ed2e789c4d310552df5042ae1b9f6e23a41ee75b884fb82e3be30c4,
0x351fa29598db362a2648b5caf73d8983e55c373edc47710e98f8139421a848520f73ae216ed9f705cd403,
0x1992b0408d16b0ae57042e26587cab86e7db88e907b9d6e21b9ecb23ee7782,
0x178ae7fba06c2b9d6e57ba0cb23ee0b82,
0x36952a32f9d04e904e47213c56cda28295d0aaa5bea9a5d07710f826021570dcfb73ddc474212161520f73a8a972bdc436ede204e1647dc1,
0x36952a32f982c0841b0400440390f87,
0x1b7af30392e33edaabd49aac73e6d9051301a1a110251344fbf08b8520a73c523d0178c33be0e87287c3683388,
0x3413ce468a0d01860e83243f0f833c7,
0x36f5e60725cdfdb557a0d0d02602f058108360800741100e1c519c1b8b,
0x10ace661a2763f99ce41fb2c8b70c35664b84,
0xccc2159ce6f38ecf5a100f71748d3c7479e811acc6425916e1860c412ac40b006c7,
0x199842b39cde71d9eb42012c8b70c35664c04,
0x840622582b222ace6f2b29e85913173a0c83,
0x20fe888b39a88ab44ecfe2159ccc374bc45dc5d2b7489647a16e186acc3,
0x1a63e5990581084001c034eb86,
0x16b18c9ffe7f7202e9bba4c12a7b6787929cd24129c1a6ec62792c0b1f77aba2e72d132e8d5507e0685c162e89fc1209093e4d094a73c524401796e18677c1d06404a7148,
0x1502e8dc0bac8b859052001a17052320103d0178c30741902243f388ebc8,
0x702ba2d40ba34c8ba27f04813e4d094a73c52440178c33be0e8320e53881f08,
0x165a7d7ac8fb6499413ab1e64a0b702c93c6a6dde4a6fcd21f81a16068ba64c80439c44ac6352e9bba7ee894d120fc13e25110a73c5211256ba86e9d9085c2c81796e18677c1d06404ab148,
0xcfae8a28273968d01860e8323670cc05c7,
0x67d79c8de4501c8a0b6ea565ab23ed926ab1e64068581a0c80439c44ac6352e9bba7ee9dba2534483f09093e25110a73c522c81796e18677c1d06404a6d08,
0xd3db3c3c94f465ce47466a81815d4e095d27751dd3774fdd3a645d13f8241212204a2689f539e2902f2dc30cef83a0c80947,
0x31acdd36325d3f4f1aa8095d1b4f6dd120d1289a27d4e7d36fe36483f494e884f0f4dace46a00a42c3900bc61ab23be0e8320410381109,
0xd22a09068fc2400c4122404b21145,
0x554a11c10b94d8e5b1b40352321d7012a454348b87f0852eabbab690a82505929eb59a6de9b5f1a72379324501c81f81a16110a73c523d0178c356477c1d0640481048,
0x1a7f6e6f4987cab1d8e5b181a1a0944d13e05e0c4ef83a3692f82339c38a860a,
0x14c926aade9fd9f5ee6f6587c64169f5352eb106868440944d13ea73c5205e30cef83a0e4190121b497c119ce010078714e,
0x9a94fab1cac829289f02f06277c1d0467380f87,
0xdd67391a282602175ad39e2902f18677c1d0720c8090da4be08ce70b,
0x526a7f6cd1b9be7234507c1301a1a110251344fa9cf148178c33be0e83202497c1182c02238a0fcc,
0x149a9fdb346e6f06868440944d13ea73c5205e30cef83a0c80925f0460b0088e28100785fce,
0x2ed502f193d3d76247d3d3c9ab2e0d16f46ee7d4dfd36ec63593b2e6175d9d02e0b08827c693f76aa03575c8c906024fc45c30a069f8539e291e80bc61ab23be0e83202403b2f9ce9c50200f0d,
0x1a704629cb5e4b01141f852160178c35860f44,
0xd4148ac94e0b0120460b09005,
0x340bbb54f5c64f1f5892e0cf4f26abcca951bf45fb59445b195c0d376a09dd7b75c9d02e0b09f5d5f75f9a4fdd8c906209760824fc45c30a069f8539e292207a02f186ac8ef83a0c80900ecbe73a714b,
0x1a05ddaa7ae3278fac497067a79355e654a8dfa2fe88bae069bb3a0583d01782c062ac840024080074da39d0b00891f83e0fc0590,
0x5daa05e327a7aec48fa7a793565c1a2de8dd95b3e1129bfa6d5413bb1512042ec3412ec1bafcd27eec6404a0c7e22e1badc34993f0850e8170584413ea73c52babeea9ba64f42c81796e18677c1d0720c80748,
0x6321b12e9b9e9e4d59fde8b795bc6cf84418a9bfb434648322e14527619cb69bba6d47e3a05c161102513ea73c52410103d0178c356477c1d024038161209c473a040c,
0xc643625d373d3c9aa402a53ffd17e225116c6570232419744991416d376a09dd9375aa25ce020740b82c1289a27d4e78a4825d828802f186ac8ef83a0481000e0460b0710b,
0x4d4ba6ec6201f999ffdac1118cae0464831828b869bbbadc4c992723504f7a0685c162122513ea73c52412ec1442ecbbb1eeafbaa6e993d0b205e5b8619df0741c8320460b0044a,
0x53249aab7aaf67d7b9bd964507c1301a1a110251344fa9cf148178c33be0e839064048070231c50200fcc,
0x3190d8974dcf4f26acfef45bf8d9f0c54dfda1a32419744dd1a8a4e5b4dddd9f4dadd9aaa5d96825d823f034740b0881289a27d4e78a5757dd5374cdd8e0bcb70c33be0e83906408c1609,
0x1b1f5e48b869bbbad672d132e8d5501a1629cf148f405e30cef83a0c81182243f47e714a,
0xc5c375ae0408539e291e80bc619df0741002304487a7109,
0x1a7b6787929d04bb4eed5322e897e012bb4510251344fa9cf14aeafbaa6e99bb1c1796e18677c1d0720c81188,
0xd05a89739747ce534558a52645d125902f058108360800741000e0440dc8f8b,
0xdd4acb505bb6225ce020290d00bc6183a0c8101b3c3d9a67109,
0x3746dd1eaa5db66f191db557b744a4c900a81a5daf763dd5f754834885d324a2689f539e2902f2dc30cef83a0e41907,
0x375a869170fe1057dd12881289a27d4e78a47a02f18677c1d03e0890f87,
0x1eb27f7202e9bba4eec104a9ed9e1e148b86eb50685c2513ea73c52929d103d01796e18677c1d03e08804007240588118c,
0xd57a937e02a068881289a27c30c189df9a811c5,
0x3770d36f4daf8d391e48a039181191170ddbe3f0b174cdd6b7719bdb64740d0f9710d14e78a47a02f2dc30cef83a0ca1107,
0x176a8178c9e9ebb123e9e9e4d597068b7a37656cf8448529bfbb269b53a05c161104fa9cf14aebf3d0178c356477c1d1c473a0902c241586040c,
0x6ec5852ecb502723504eee7349047eeeec11901290a0c7e120bb96eb5bb8cdedb1121f23ab881a1a110ba653ea73c5205e5b8619df0741946]
private def records66 : List Nat := [
0x2ed464f0a502f74dd3d7190c7d624b833d3c9aa403cca94fff46fd17ed6089445b18740b8881289f539e291e80bc619df0481001f39d02c03c9,
0x6b8119012831f82100c55910701c1146,
0x702bb4cc88b86edfbad69cf148f405e30cef83a0c81002303e47e110a,
0x6321b12e9b9e9e4d59fde8b7f1b3e18a9bfa6d77a552ecb8507e068e8161102513ea73c52bafc178c356477c1d024080119208585866d4c,
0x6321b12e9b9e9e4d59fdeec3a2de56f1aee7cf844189413a6fe9bb1f8e8171102513ea73c52412ebf05e30d591df0741901203e73a9042c2c397c418e,
0x6eeb504eeeda6d6ef3992ef1349fbb19012831f8bbbd04162eafbaa6ee9ba66eb5a73c522c81796e18677c1d04607c9048,
0xc293c3c5c34f6dd5a09541760c94f77add6a881294e78a5754ddd27a02f2dc30cef83a08c0f87,
0x199214a7f6abd251344f8b22dc0b0189df0dd3506,
0x1b9bc7c0401a1a01783a9aa0fc4,
0x3746dd1eaa5db66476d76ffe09006977bddf66f5df29322d757ddbb754ddd20d22174c9289a27d4e78a40bcb70c33be0e85,
0x1ba27f048242aadd164c926bbe6ee3320e437a82db7af6c9cb54044b9c04216b912cbbf53e4d094068684429cf1481796e18677c4,
0x7b649a40458f97993f048312ac242b80ce4378c8b7af6cb6f540e701085ae44b01a1a110a73c520325823aeff2c81796e1860ec4,
0xc5c29056121539e291e80bc619de73a0945,
0x67f7633ac42a41a1708005e0e8e23af0206d46,
0x2e4536b425dd822202558dbf0c145c3782ce468a5c0ebb191729dc53701de06c728402e0b088539e290192c11c082247a02f1864c8ef03a3888607,
0x3559a2d781c80c82d57b74da214e78a4064b04702f1867781d03e0342026a06e038108b,
0xd5668b48507624880c3062118380829a810c7,
0x1a435c941412ad669b7bb07c6a6d72472302992723a7f6e07900c845ae03aace42fc2f091f8584401035090bc1ef0184ae99bc2c8e9600cbbfe9cf148b205e5b8619c49a81b86,
0xcc9581f2f4bea2c935e1b32accba88539e290192c11d77f9640bcb70c33893505,
0x18bbf12bc0eb09081a17068a73c522c8178c33bc0e81f01a9aa0948,
0x690d7250504ab59a6deec1f1a9b5c91c8c0a2e1a7d60e45aab79f5e723452e07ba7cc8b80ef1165ae2db0debc3e0c19290d240d4bc1c101f85c160684429cf14a12ba640c9608ebbfef013d01796e1867104,
0xeb809521760c6b3282a08321a5611d376315c5375fbc9604fef62fef43f0b14e7818264e5b746dc0647220aa4740d0a40bc61ab23bc0e8e282401c6d49,
0x1412ec1a6ec12bbb5f82100b018ab208c0901f01601c114a,
0x13522ef63962e1bc5ef1583916aadd8c391acb7aed9dcc2e6f3785c16068a73c0c9604c9cb6e8db80c8e441548e81a148b23d0178c35647781d1c50493548,
0x33ffb582231978b901170dc52c728404853fb320b82c099396dd1b701aa91d035785c809322d559de33789de0374ccb04701977fa214e78a47a1640bcb70c30486d05,
0x18c875cb10129e9e4d5a42ec154a505412c23a2fcd2a6ec62a22eebf792c0bc56c5fbc6e72d5004cba36e031f8e816110a73c52ba640c23aeffbc063a552f130681796e1860904,
0x34c79206a4b32c72b20a0bc1603108c0e9ce0420380f89,
0x3db24d2022d3eb9f2f371ce468a5df667289978fcc9f8241895e075848578ec75789de02065dff4e7a200d0a45902f2dc30c3,
0x514ad0c4c0401a14817c2887e0fc4,
0x34fa9206a31cac8282f08c0f81d031084e707,
0x34c1d2632b0b500581083606e088d987,
0xd3cb410cb82208160ac7bcfc05,
0xd893d4d9ef4fbd1c2f35e5316dbb51f8c7e7190eb80953c610121591d67b793d21282d6b34dbdddb255e4a93481075b32740b0ee2bc5474cc95328d0643908956868a0a40d78d924e57791d35f2c11c06789585e423f1e85902f2dc7781283119e0b07,
0xd893d4d9ef4fb89819e0f00727015825c7,
0x34f2d0432e1bcd470de5a260410cf0781f8073de4e02b09,
0x3470bcd5bd9f6afdd825ae4643797d21283d6b34dbc5b6ed205e740b08a0a5441e85902f264208da03119e41c3f00e05ae74b,
0x53ddb66d1683af25bcc6f2bf1912c91c8ad0e72b4507e7715e2992a65bc8c521a01a3229aff12b0bc86582380c2c8f405e5b8ef02506233c6,
0x34fe921737841983f333b28343402f8e8208da4be07c0e81884038a0502106c0dc1f8f,
0x2a9562b26bcb876253cb3d4d03f16dbb51f8c7e7026c643ae3f0ee2bbab611d212839a54dfbc82c0c5600fd251e85902f184208129b40621f01eb9d90a474b,
0xd307498cac67254cf737d3fa48418100c8fdd82579bd09379a9a54dfc95792a4d2041c315b62f25811d5b1b5dedc0ea05e663f0b82c3c4eead1d33254cb7918a43403464535fe2561790cb0470187a1640bcb71de04a0c45,
0x1641659ba745dcbce6a65bc8cc8a6bfc4ac01a14868bc840c9608e2c81796e3bc0944,
0x32cdb20aee538717882f060e703,
0x33fbb19bd3588945e3d61012cc988ee0b80d53a379e82f0601fc3,
0x6debcc114b9beb43068521a01783e074d961fcd58507148,
0xd6368a21537038b8290192c11c0be3a1de07d21cdabad87a7109,
0x1b7af30452e6fb17ef43320809976e039664c4a746f3d39261f958e2f1a70ddc3184d5724341a14868789dd5bc848ebcecb23d01796e3bc0c04,
0x2fdd9a4320254dfc18fc695498de4b4c1a4d2041d2b1a2c7255fb6f5e60f15e42064b17a2bc82c2808a0a4315803f1e85902f2dc7781d03e07a5f87,
0xb4e2a03ce3e0fece6f39abc4591e8260b70c20621f020014046038452fb00c3e4d,
0x66999a9e6a59c7c859a276f497887652c84c16e1840c43e04002808c0708a5fa018c,
0x68d93ed6c55282c5c14065113bd2e9fb8c9e7c3ba3e85f3f4e9fd49a403a1dc58e95406b40631aca12d76a6c4900820c8d64647756f215005c3d0b205e5b81883a38a3380a0669a934dce842046664e,
0x27e9d5667cb8192c11c778124d473a1c85,
0x154ab15935e5c3b129e59e9681b8b6dda813688311dc57756c01f8f42c8178c21040903e03d73b2142201b1580b4c,
0xd62b16dbb4ee2bbaa7a1640bc6103d73b214da3f15022289,
0x1a2fe88d5046f5354a4d59706c4a7967a5a06e04ddea7f7b8a6f518c858cd71f8a125ac049f99a78ce8171dc577548e5501a5011414ac23a4250734a9bf7905818ac01fb4a3d0b205e308ef0240620e8e283d73a088a,
0x6f4d83af5545af4fbc86f3bbd151414862b007e05e5b8ef03a38a0f4334d49a6e74a,
0x2624c95599f2e064b0471645b8ef0249a81c85,
0xceaf375cdcf7abde4b0722d7acdcdecb5e8e0d0d0065e777a282f2dc7781d1c507c0f47,
0x1f12b43b17cb238c3081d1c50790fc6,
0x7c43129afb80c0c9608e2c8611de0490f84,
0x8997ada297ae834295ebf79dde420bcb71de0747145,
0x53ddb66d16030c03503bc0e83f03c97c6608,
0xde5f16dbb47a0982642083f0cf078038da39d158228b,
0x344ad71b4e4decb3ffc642226b958d900095ca7714d3c610121591d2159eca0f793d36f776d6b3798e95792a4d2041d7b1cc8740b82c0d0ee2bc4eeade8a8922829391e3649395dc0f2c11c645ebf79d818085ec37908fc7a1640bcb71de0746d05,
0x1bd0c80b94ee292381031017c743bc0921e9c436a0888]
private def records67 : List Nat := [
0xcd33353cd4b38f90b2309a82fd00c0dc5,
0x19bdc0091155a719fc6f6b4064a0b7887653d0b22dc309ce88a5faf7c6,
0x66f500267af9c6da71a2758adbdad1131706b7ba385e63ed6f6d1d95dc578b4a2c8f41305b8610310fc0f011b9d114bf4a,
0x19f1e7531e9eb3da7eef273d0c00c26a00f83403c0580580d04273a1100a2fc0dc1b10,
0x9bdb655676cda2c081806a0118380820480e8e203c058660b,
0x37b8dedf193dd36221017a1d6374d8dddba55e4a740b82c73889391e36493958fd3b0e811ac8c8480417b4bbab2024d7b99897b3a29703820645ebe295ec379d91d2c018f15e42345e8a7a1640bcb71de0741085,
0x183af75bdccc4bd9d14b81c10bd84521a1e20325823af45322f5fbceef212c81796e3bc0e84,
0xdc0e085c8965eee645ebf79d91d2c0180d0a579082f2dc7783,
0x6afd459326a05f81f04008c6606,
0x664312b23bbe4944d13e2c8b71df0625f81f07e9a81b88,
0xdef62a24d7be9bdb6280890210b5c89645e20d0a4343c5790def25902f2dc0ec3,
0xd1c2f356f67dac5b6ed1e82609907e062e741e1b40462289,
0xd3cf267cf3f26ad16f44aa8233ff90174dc64f445f03a03f762202558deb94d89a963558e0d1d02e3b8aeea9289f521283e9575a8a97bcdeff7909647a02f2dc0f83f0313300f0222ca5886d0b,
0x142a480ac6ee9ba6c4c44091d0e20421000f0221b5038068a,
0x66f500267af9c6da71a2758adbdad1131706f2fbdb47657715e2d28b23d04c16e1841f9ce8cf07803856082114bf4c,
0x3297d24f2998a89922c660160225f8c485,
0xd3474b4b9ff58dcac224f8e3d3df137c3c7e347fd8da047e66a46437c2cec30a1897c1d36f5acdddbe3648e42296dbdbd73a98fc0d1d02e0a42c3babce2244a27da55d6b7bcdefe72535a8b3c5790a642a1647a02f2dc0f8e20313305f87,
0x26a6b963024fccd3c7484a0f1d03f0315641000a2ca5880889,
0x69b1832359192f8d34976b08e9bfa12c62501e4b0114b66ef8bd2aeb51507e148581a1e27756f21bdfd124faf793d0b205e5b81f1c40626606,
0x358dd80220c5425aec3f0b80be3a07e08121c5,
0x34fdcf8a0e82106c0dc068070640ccbf09,
0x13f4e9fdbbe4944d13e2dc77c1886e73b3506,
0x66f500267af9c6da71a2758adbdad1131705dc57887652c8f42dc309592fd1149c46,
0x34f5c7d62502f2e1cf5726bd17346cdf2f7b6d11b430df27420e7c5fdf8d604e8a3f1d0ee2defe4a2689f695790df2b7bc9647a02f2dc0c43704090ce74320660344fcb,
0xd3d76247d3d5d02f2e1aa4f3517b4e5d1c37cbdedba51647a16e1841f818880080e74078965fa228b,
0x6327ba6e9c9201529ffe8bfa2568807c1f8188421001000d01412c22ca,
0x1a7ae3ea05e5c379a8e10fc0c44009615af786,
0x480ba6d0a9850c42513e3be7101881a4046d46,
0x67ab54ac4a2f69cbbe7e2db76afa1be7688bbbb69bf9de462be64d2a78c6404a0c7e29b13a0587714944faf91449dd5d2af21b8996db0debe5526be3ef791a0f42c81796e07c7101884073a0688,
0x1a5a6c6d00d48c869a3987e3a03190c06c4,
0x1a7d5905be8efa5be45dd5bc86f7f448944faf792c8f405e5b81f1c40621006,
0x3634b2d712401a1806a00e81883c08e5fc7,
0x9bd7beed88916e3be0f8e20310dc5f87,
0xd263776d307a54ac775acfb37d4b2d715f57e33c9923917d3a4d7c7a684a0fc2c0d0f15e437bcdefe7a1640bcb703e3880c45,
0x1f1a9b7c91c8941ef91d2a61fbcf471b3186fad4487e161dd5bc84f42c81796e07c7104,
0x1a6d64a77237a312f91a74661fbcfef3d3187ce068587756f21bdfcb23d01796e38a0c04,
0x1a6c6fa5bbb6845790844740f80c4402b220e0388,
0xcf933a9e617378f4f7cad3f6935f37539df3b2b1df4ad37df2392358225117e33197d9bc83f1d02e0b0343c4eeadefeaa0344a2689f5f637d7def3a55e427a1640bcb703e73a41c5,
0x67f7ba6f7a850c4550944f8e31df0747141881a01c6d48,
0x6c4a7ae7aba05e2db768f42640c44039d368fc1412a37fa228a,
0xc64f4e4df731f49ab2e0dd3745bd1bb3fb8982640e83e031084201ce81a12e0f0071b4058040f,
0x6fb98fa4d597068b9a3662db76a88dbeecf42640e83e031084201ce81a12e0f0070983680b0e,
0xdf731f49af2e1d17346cc5b6ed5117de9e80e83e031084201ce81a12e0f09909801c6d0d,
0x6fbfbede6d39b573e2fee9bf34a9e319012831f8a6c6fa53a1dc57756f7f5501a2513ebec6f79d2af212c8f405e5b8e2b9d20d2186,
0x6b153ed69d78b6dda7715dd53d0b205e30818b9d90a0f4da02312e228a,
0x6e9b9fde327a23688bf0ce8bc85542513ebedefb1bdfef7906b4005e5b8e2b9d90a0381e81a04625ca,
0xd3cf267cf3f26aaa545fc64f44ad1116dd8ab7e2c19a00c94f1825ae5f6e0d3b8b7bcdeff7d8d21283e957909647a02f2dc715ce84090a0381eaca588068b,
0x2725e83793df2a935ea3563de6fe23c57bfaa80d1289a5ef3361d057631a8fc024fdde81190df8f611b18bb1a54df8c5605636d65f22e45f822e3baa3f5f6ba55e437d8df5e591e80bcb703e73a6d05,
0x1b127ab935552ac56f29be5ef6dbe267c38fc596a3fef7b4c85449ae8fdea14312fc97e0127eeec6d023f3352321bf1cd2b08e9bf18ac0ac6d8c6b2f915dafc19cadc8bed74a1f85c1a1e27756f21bdfe3a068944d13ebec6fafbde4f42c81796e07ce744,
0x514ba3ec7d850c406852251344f9200d126152eb5bf2ef79bdfefb1bebc1796e07c6d44,
0xde83567d3fbe24c97e69c8877a4c900a81a5d6b7e5a7c9a1297d8df5ef15e437bcdefe5902f2dc0f83,
0x6643129fdbbe526b326fa94f934251964523abbee9c31f04c042fcfbdfef7978af21068521a0b205e5b82,
0xd56f6122c990a8ad16f6cc6603,
0x1aaf53e4d0940580c66a06e03877c6,
0x3e24854d7a4170191d2c019db481075fabfd24d7e9cfaf413cea2cb22977d8f8260a4342b57e8a591d2a80d1640bc189c53680fc5,
0x1a6bef5df112c03258238b238c714da1de0783086,
0x3416e60d6280a09cea358ddd1b413991729dc062e0a4342b57e8a591d2a80d11c0bce283e3bd1d01103c1860909,
0x1bc0efdbbf641a60a12928f42c8179c53680f8ef39d0440f08,
0x379bdeab170bf0093f766950934dfbf3231280f25808a5fba3f0a42c258aa0357eb91cc1425251e85902f062714da1de73a0887,
0x1452fd9ba3e2e12420c08064bf7ef25030525692c06afd783a4049bfabf44f405e0c4e29b43327786,
0x1929fbbbad4d2190120d29c1831f848062ba3de4b01141f852162fd783a404fa755abcefd5bf8526fe95a4b1548e81a1a2fd13d0b205e0c4e29b43320f46,
0x4d2a78e9c119012cfa0c7e2fbfa6c6fa5beceb1b60a12928e81620e4fa755631ac73b4deabcefd5bf8526fe95abf452c5523a06868172fe33d0b205e0c4e29b4332e746,
0xdd1b7aedd1f744a401a5d6b7f2dfc69f5fc3fd24d2041c292b57e8a591d2a80d5fae0bc189c53686645,
0x378cba9b559dfb2472b57e8a580d1e80bce29b408c1c0390240787789]
private def records68 : List Nat := [
0x1b3467511901263de0c7e2eaf8b846856a3a392fd392aeb5bfa6c2bf45164cafd7152fe74b01a3d0b205e0c4e29b407830c6,
0xf8d78be493aad59f533d67b7aef897f5c9575aa7c9a1297f48fc2c0d0ad2580d5fae2a2648b584725fa77f3dfa27a1640bc189c53680f05,
0x6c55bf0e2db8c9ee9b9fdd8c6b2f915da9b18b860cd0064a78c12d72909414d260ac23a6fe1292aeb5250903508eb1aab39d46e6f63dc62501e4b0114bfb4e4bf4ec245932152fe7bf5c7e170521606856afd14b154068f42c81783138a6d04,
0x2d65f22c653637db9a96351fe9924d7478b8ad5fa296034a01289a27d0a5fde0bc189c519c77c234740481109,
0x1a78c6404a0c7e018ab25881144,
0x1b0926bfc6e8fbfccd2a6ff4a77555abf452c06914149e416062b007e251344fa14bfbcf42c81783138a0f5ce9df08c3088,
0xdd1e9024d21584ad5fa2960344a2689f4297f782f062714671df1860947,
0xd3da095d5b760dfef504f0f253a094ddce5b7faab57e8bc82c0988a0a44a4297f782f0627141eb9d3be1187,
0x6e8f4992015034bfe6144f9342515abf452c06afef4505205e0c4e283d73a77c6,
0xdd1e93480ad5fa2960340bc189c519c1102101c1006649,
0x1b6fce4aacefd34581a1a04c5000c960c8b80c8e56afd105e0e8671de0486606,
0x16b18c9ffe7f720272db8a6f551715abf452c5537a0684c4505218ac01fab0bfeefef05e0c4e283d73a0886,
0xdffa48418100c9800ff5075fff585ff77e8a580d5fde8a0a40bc189c507ae745,
0x3075fff792d60062580d5fde262282960060bc189c507a7785,
0x6ffd480540d214bad53e253005c00c4c450524b01abfbc1783138a0f44,
0x15c06af337868bf452c8e954068179c50fd3544,
0x163dce4b346fd3b095a2de0e8320100781182c022080660a,
0x1b80eb0238161b587c7784,
0x1a6ee755bbeeaf3bf5526c02dc8a6d504160688e954de834480127e064832c7d85300db17f0074b01a56afd1bfbc1783138a9044,
0xdf4b7dbd636c6359804dfaaeeaa4d21585760e01f0a601a09068fc24163ed8bf803dfde960342e2b57e89e85902f0627143,
0x19ead52b128bda72ef9f8b6ddabe76fa1be96f91c9288bf1ab81a6fcd2bfcf4a7756f25a3cc6404a420d20c7e1201f8e8161128393e11256abcee2db0debf5526feac256afd10430111a05c3d0b205e0c41d0253be1146,
0x3e25db7417e04a02293eb991db5d13809cea2cb5c5b61bd7eaa7c290d0ad021ce225808c1d2024dfd5857e89640bc1883a04a77c5,
0x63f1bd963f38c875c04ab8108090ac9e90acf6505edab59a6deeedf19e4c9140722a23f1212bc0e4abc96b023a58033015fe9269020eb087e3a0581a15abf4410e7112c044f42c8178310740944,
0x2224fff58d901729dc5210121593ceaa2e2248a5c0e645c06ad5fa2086022064b0470a4c1425251e85902f062090ef0420d81b80e39d3685f8b,
0x34dad37f7609a4095fe6fc089db4ad3ebd04f3a8b2d716033250b82c480937f5792c1d014a29703991701e02ead4b0470a4342257e88218088187a1640bc1883a3bc6d05,
0xd36b391dd83a502578bbf02c5e4b0740528a5c0f2c0a434224080193b0b91e3649816037808991701e02e472b57e88fc7a1640bc1883a3bc1145,
0x490082abdbda4de77576c9c8e75114868b81cc8b80d5abf4410c0440c9608e3d0b205e0c4121de0841b03701c36a044a,
0x412a7b6ec19e1e4a7a6d701fc075c8c0b01bfe9269020e80a514b81cc8b80c8e9600c148581a15abf441044b011c05c178310747784,
0x6eada83b6929e7d7a6d5e416301725134b89969d476c37afd5c0855a0430111a2fd105e0c41d06e03841c6,
0x68a79f5eed9edaeada824a7c05c944d13eb89969d476c37afd5c0855a0430111a2fd172302305e0c41d06e0389006,
0x3e2505f752991db5d12292b57e8821ce2253b09640bce203a0841b04006e0381903304002e110d,
0xd37f255a1b75a8c809069063f090604f3b0d37682604ae46046224ad579b2d716d86f5faa2e0d0ad5fa20860224a2689f60427a1640bc1883a0dc0705,
0x69bf2fee9b59b56cd19d46f9163dc581a0e4bf4eec156afd11501787e074090cc2b28e8160112c30c8100c,
0x3e35703923903f0b00bd590580441045,
0x3716056c7be05a690c8095fe7063f03422580b9c97e9b05094950a5d6a2a7f57e8821808e0427a1640bc1883a03a1145,
0x6327be0740c0b412d72909416b59a6dfc679324722f91a6c702f60a123524ab1aeb5ab1c54853fa1f81a3a05856afd104112c0453ec084f42c8178310740744,
0xcac225f673ffe94eeaceab391cea22e0a42c0d0895d6a086022405d366a58d47fa642a24d81483580ba7d818929810ab57e8b90a078d920fc7a1640bc1883a0820445,
0x104a9f9a2c67b3bb06787929e9b9a6d7033f1b247207e1615abf4494352c6a3fd3215126c0a7031c0841ac05c178310741044,
0x34d8dfe77c89a4c1537f090c5253c9605e0b3ebcea2cb5c4c7be06b74d9a9631c947fdd6b7e9a642a24d814e0629f129810e02e3f0342c0d0ad5fa2082258089e85902f0620e83,
0x1f12a2390b00db80c8e9600c482fd5edbfa49a4083afd3320e4a0b4deb7ae755db14085ae4c0dd12e7010c044521a15abf44b205e0c42,
0x33a8ed9782e0126f53a32ccccbb79fde7b178d386ee1aaf81cab57e88d00bc1,
0x2f4eabc0c01,
0x68f5a87e055a46612048d6082b941101f238ac86,
0x1bd963f19c663f323ab019e0943f1de0784c9ce82701c2b0a,
0x6fd94524eac3329093e482971a4be659a60f9a3595e19e070160250841b0371c504e078a,
0x33eba293a8b2d714673ed525fdb2414c1f352024c6b2bc0e86781c058108b79992fe3949,
0x1b9bee0f6b4cbf54903508eb19f0498d65781d01c058108cc9c52fe20c8,
0xc0277ecd6177ca29737aa951fd8a2080f86b03a19e0b0230252dc1b81f81f30009cb,
0x34f6824905233215d32f1530b251f35fc2648b1ac592bc0b0230250845b8cc2460440989,
0x332204758268cb5c5821d5d8259efb40acf131f4b7a8b1646b2bc0e86781c058118128422dc1b8e297f330078d,
0x1c126ae13054b081d02c0dc0fc1299803e09c8,
0x1992979ac08e2ca7882508c1c03916e04c7788,
0x6e8d5523aba26e04f934c1463394824278a985c13f04db09164c854e6a6559964101307c358b25781d01c0581b81f8250846608,
0x1b9bee0f68101f0d60740fccc9df9aa07c6,
0x3324294bad2e382addf29f4cb307480591acaf03a0581b81f9992dc77c7,
0x3992408a52677ecbc500989907480062a8081ac5903a6ea1b81f9992dc778da01e38c09cb,
0x18498292a967a52f267c29a3be0f42c95e058118411b40440986,
0x705993b05b08090a5d6659a60f9a83a400308ec15e64358b25781d02c0dc0fccc96e3680788,
0xcfaf391a29db4673f8419210c9e260b74cde092cb5c5ed60bb5811d2c01982bf3c260f9074806b164af03a0581b81f8253325b87,
0x28a5ebb51fe08727535f4cdf89584b1cf4818238201a485822ff43e41d82f8986b164af03a0581b81f8253327787,
0x1c156971bf553ec187fac17e4083a6593595e0740b03703f04a6646,
0x1fc24278a985c13e97599214c14d3e4d094e6a6591513245ac2c18cd62c95e0740b03703f04a77c6,
0xdcde7cbc9d574c9828d61832d848b2642a60c732accb2080f8592bc0e81606e07e0945,
0xdb73559c9c475c55753128b265cd0a8af03a058714bf8243307787]
private def records69 : List Nat := [
0x1cc9144827d7a54e751f12648b7e1499a971a5d6659b4b9e13298b8b56e265aaea625164cb9a151344fb069c19c7c040d62c95e0740b03703f3300786,
0x33a8cfaf77ca29737d47f7060d7834b2d7155d4c4d3168b2642a734080983e60ce6b2bc0e81606e07e6605,
0x382ad2e37eaff582ba7d32cc1d2060da6b2bc0e81606e07e77c5,
0x6f5dba35148e95407471467c3f38c3406,
0x5e2fc3faa4ce92f48332a8ff07193a99fb80c8e9600cc1be4083b06dc19c4c0439ea60f9a2c8d65781d02c0dc0fc4,
0x17a474ab8b4209ee490d729a78d668f59056c079324722f5d9caddd5be290fe24ea8ff1248332b80c8e358f42c95e0740b01f1de04e33c6882438a308a,
0x2ed6f53fcd11b46cd1bb445aa87a03a38c715d78987e225c7,
0xe98481a9484b18d64ecb62fd36ef2537f74cceab3e3e7d83b8f4e694ea798525740ece3348fe0d28b52934f2c7e720a825201efb4f3d3db497d02b3cecf13f860eb251ff1267c9a3297ca634c1f351f4b7b933e1be0192c49d51fe249066570191c6b2bc0e81606e3bc09c678d10487149,
0x176a8e1799411a22e81d9c669e58fce9e79e77f09c969b5792ec1905412d72359a3d7c6c91c87e65829ee612929dc79ffe5bd933e4d1a43f8a8fd20cc880a5248e033267c0f4358b25781d02c07c778138d10481f8111b401e050c,
0x3f83baba6534e4846b3484d1eac678c220c583dbe17c547f89241991ac7a164af03a0580f8ef0271a20903f02236803cb,
0xe98481a9484cad719ed86f55676d1a2d20525ef85307cd6f8064b047547f89241991acaf03a0581b8ef0271a2090e21b4406070b,
0xbd23716e94484f734d3eb91acc82b47abc960391392ce56eeafe183f888315f1487f1be49d51fe249066583c9ac7a164af03a0581b8ef02719e34412022368054b,
0x75c8d66415a3d5e4b00d65a209d6510727e0f46,
0x1a7b67898157f09d06725c20f24721f9960a7b984a4a771f081c1f64a3a43f8df08ea8ff124833244b079358f42c95e0740b0371de04e33c688240446d0a,
0xd703445dd3338cc0536d1c7e720a8252053cf4f6e107497cf3b3c4cf6bf84947267c9a34c1f35487f00611d51fe24906646b2bc0e81606e3bc09c688240fc0888393f12e30cd,
0xd212483d234d3e951accf7347ae107604e4aeeae10f9f4ef392390854e058429014a4df1933e1487f1be01927547f892419919170191c8960f26b1e8592bc0e81606e3bc09c678d10480889,
0x511d8c9e3639e869a7a066815a79c908d64f7dd0020192f8933e4d18fa5bd3d0d65781601e08808c4,
0xd212483d23a649c6b03a79e0f8ef02703c1081101c738068b,
0xcff32b4243484d1ea6a46b3846d6aa404e334a6c7e6c153cf094f3aea6fe0eeac99f268e4cf801847625845a407a1ac592bc0e81603e3bc09c0f0e53691d49,
0xcff2c64ad5aa9014a68184703a78e0f8ef022408e707,
0x604db02b1b6b1544f776c815cde3e5e64b091693ab0a3ce8f58d66909350f42c8d607c7781384404b1d24381b73a660a,
0x2f17f5f85267497c8189240591acdd43701e1ca6645,
0x178bf0a4ce92fc49202c8d66ea1b80f0e52dc1b06,
0x1791c89c9672b0740f8678d12103086,
0x32b51b222517b4dfb90ac9022c3130f79383f15024189,
0x16b28e183b68b979309b549e69eaef298b6dda9c663f1b123f3a79e79dfc309934a909a78c90905412a69f5c9ee612c24e4a933e4d1a43f8a5a708fac308b48332a8fe9a3be08e3d0d62c95e0740b01f1de04e33c68825330e74a,
0xd32a481a9484e12384ee12b844e1169062599547f4c1f35933e1be1acaf03a0581b8ef02719e3447,
0xcfaf391b2d715b43b62246f60e3559d317701f34064b0472296d7e248b41c6b2bc0e81603e3bc718678d00860909,
0x512bf66d9990ab0c2860ec49143581d02c07c778e30cf1a010c8,
0xe123484e806a46426b03a78e0f8ef02773806c7,
0x3848d2121003a78e0f8ef0277388607,
0x33fcb192b56aa405b9f4fad32a48614f852e4c6b03a79e0f8ef027084e707,
0xd6374d883c408068400444071d07,
0x511d8c9e3633ed679fa3768b79c8ddd5c2aeb7bcfa77995914d020c190f4358b219e3410201a10008d4487e13080ca,
0x3ed55c6b02703e6043,
0x69b5bb064150481d02c08c09c121070204708,
0x3014ff46b03a3bc0f03f01d3005bc7,
0x35aceb91a6e16374cce47487f06b2bc0e81604604e33c6801a04807c8380e2dc30cd,
0x640bdc6f73bdbde2c2d70b3c2be327ba6c8042a444c2b7c6c91c88ca6a49a0b4c844b9cc22e761ac20afb1f69e7832a51d0064a434903524cf93440c9608e4530a9c28f09f93b7c7c0d62c8f45781d02c0dc778138cf4088648,
0x1a256b8dbd967ff42a480a5267a79c67041b123f38c875c552b59a11634df1b03fa9264d1c99f0a43f80324ea5a69a3be08e72324111ac3595e0580f8ef02719e0f1ce8222651d020ab240407ce,
0xd12b5c6decb3ffa152404f4f4a4aa9820d08be34e3347ad891f9c6b3190c9a3933e00649d4b4d3477c11c223586b2bc0b01f1de04e33c1e39d0444ca3a13f40406cd,
0xc64f16dcf3b3d0d3ce6b28f73a4c80f0443682b47,
0x2f17f5499d25f201646b3750dc1086101e0886647,
0x7071bdcee0378ad9980a6aec2fe0ca3d6055d730bb9ee70b96b2b1bc92969d2a8e99caddd57716983e6a90fe29a3be00c9608e4530a9c28f09f93b7c7c020c2dcb2358f45781d02c0dc778138cf4083088,
0x75c9ee70bbc2c70b9c91c87e658284a4a42a444a43f82029492380cc99f0358f42c95e0740b01f1de04e33c1e39d0440403f024388808e,
0x684763256c30f071a5b6e03a68ef823914c2a70a3939f05781d02c07c778138cf1a0810110100fc090c,
0x2f351c3794bb5445c7e338ce0831f9e17b85cbf322256374b4b05092412548558618b267c9a34d1df047229854e147273e13919e86b164af03a0580f8ef02719e341020221861f8b,
0x2c14254b4c95423e01ac660e2aa35889618f391e18210616f4d1df047229854e14784fc9dbe3e07a164af03a0581b8ef02719e8107,
0x1fc242bf66e03c037071239143581d02c3bc718678d003a7148,
0x345bcf4f38cd891f9aa304e0f04b8100482b07,
0xd5d859ff46b03a3bc09c1e01d0fc5bc7,
0xe04e43b540ce163193d3d6646b9866dc073dcc8574cfe1391c9a31f4b7b487f00611d867a25865c9c8a1e86b2bc0e8161de04e33c6839d03c0684001d12e30cd,
0x181568f51920c7e29a7d2a72b77570d1cfa77944b0cbd3090352909b73c47dc3270a9c28f09f7c2f8df24e358f42c95e0740b0371de04e33c6,
0x1c037c4322a23b6f512e700c9608e500b20580f8ef0ce1847106,
0x231580fccd1ea3208204e1023a07e07a5507,
0xdb77558e0d28b0192c2800e81603e3bc338e282402e6609,
0x2bb53634259203104160543f524e15385fc1cf85307cd6f8ee2c191ace1aeeeaa8186991c6b1647a2bc0e81606e3bc09c6107e07a6649,
0x6763cc30d9c1a70dbbd7700dac24ec3570d3df01d02c0dc778138c20fc6d48,
0xdb53834d5d9861b73b2dfb386ec9ca051d207081986ae1a7be03a0581b8ef0271841f87,
0x1b6c6ae0740f8ef0270803903207c04a660a,
0x8c54dfd80f21a547ac82b7f9c18fc617f5e4d4a3a561530761c37ecd60f85307cd28147481c206474aa61ab869ef9271ac7a2bc5903a0581b8ef0271840947,
0x118a9bfb01e434a8f59056ff3831f83581383d5641144,
0x3bd4fef5e4d2920611caa49c7a03a78e778139c50480f5ce81f01c088b,
0xd1b27dad8ab7b6df2f7c9b2d5339c9498bc5193ff574dcfefbd46524846b3528e80100c9873b19857db9f85fe1cba561532041d4c1f35933e0a0474aa35986fdebb701e1c64761ab869ef9271ac7a164af03a0581b8ef0271846647]
private def records70 : List Nat := [
0x4e4b6ee98bc1a516c3a70e3c3579adf00c96140c34d5e0740b0371de04e3086,
0x4e4b6ee98bc1a79a03258501165781d02c07c778671c53300908,
0x709b548d29eaef297929e38b6dda9054128fc6719a4275cb123f32427b9c2f69a7af26f8933e4d1a43f860a12a944f43595e05820813825368ac82239d0340f4a,
0x9214d3d2136e7d637877e126d652d2e769bd528d4d2c11f2f854c2532241893a9b614855861db5722cf84cab32cd3477c0184749c6b1647a2bc0e81603e3bc09c670c338a6609,
0xd08b4b4f8cc1409f5e4d49309612b528ba9b215614c1f354d1df0471e8af1ac0b0371de04e30c3e19973a0949,
0xf8d027d4935289e86b2bc09dce9b401e07c5,
0x664fea975a48c9035253199660e900b23595e0581b8cc9b403c8646,
0x17e65ac112b1ba4270f7c3d684560a96d84aa517536c5fa68ef8550f4578d60740b03708204e718200c338a665ce82487e0f0e,
0x345faa583bd03b3d3ce334f2d891f9e17b4a4e1cb0954a2ea6cb7b267c9a3933e00611d271e8af1ac0e8161de04e1006181638ae741203d03c6d0d,
0xd17ea960ef40ecf4f38cd3cb6247e7268cb7aaf03a058208139c6080058e282475e2b0b,
0xa094dddd838588240e81603e08c09c0b0240204709,
0xdd333dcff5ae5247298d21fc41d201acaf02c0dc30ccc81e23a0687,
0xe1fb4a4c643845e202fc61ffbd61f793019396e1f3701e1e6aa6153073e1878ef9875a81869c9c471acaf03a0581b8ef02738a0787,
0xd29387ee81933e00611d272bc0e8161de04e1000b1c50482b09,
0x16b27ff63080c39e9490308eb73c62b02a493581d3c707c7781381638ae741203d03e088c,
0x6787fe904ba669bbb08de4d7234da7b70ffdea0ca94464c41e321c41462b02a49c40f0f9b80f0f3c2a60ec3c554928f267c290fe37c0308e939409cb70ebc34cd63d15e0740b0371de04e7146,
0xdb9f2b612b879d307cd4846b2bc0b0371de04e30c12b9d4066649,
0x921a652136e7d637877e127885888fccd2d2c154a3854fe09062509484ea6dc078069916dea25884e1d6a061a6f853477c6f8064b0471ac7a2bc0e81606e3bc09c5,
0x67f963256ad5480d0a9f5a054908d67f0c4aa513df42019242c16fc4ac299ba67f10d23a580339e8fa5bddf0d63d15e2c81d02c0dc7784,
0x511da07e7a9a59e3f1a796c4d023f393465bda68ef83d15e058098129321042b06,
0xcff2c64ac0e9ce3af4068105,
0x36f5e61737e0e20e81f43f9aa718683653007149,
0x6b59a6ee88bba973e65ae29ff76c44b115412787d7234da7b412a467da93054a59e94b08342c44eb55202e9b8ca6321c4464a3c99f0a43f8a68ef8df29514fad2e78debf56e08ce692fa60f9a393b6fc0944d310f48242888d65781d02c0dc098618257382088,
0x35aae226406847cdd8d88bef9497fe04a269887d307cd241211acaf03a0581b8130c304ae707,
0x1b08f5ca6d4d49e1ec68d369eda59c1260a91984aa5175350a9c1c672d504e7ff928e90fe29a3be37ca5453eb4b9eb82339a4bff025134c43e983e692090b119111ac358f45781d02c0dc09861825404eb48,
0x1c446c6a3ccd48d663213581602604a06c4,
0x1c0afb73581d1df87a7180d00e0806d48,
0x28253773c3bc91a6d3db58d824c15233528c24ea6e23ea02827391cfeec64ad251ff1be1914a8da5cf5c119cd25e9a5307cd62334d4df0906236405d3788ea7df84844a621e6b1e8af03a0581b8130c304a8107,
0x688ba2ff11f9cb54007477c61c3d38c068da898502338a,
0x2e46054dae0e3391e2473c3c69b4f6aa4094f3f48cc6534f3b192c16223251ff1267c9a26452a2901289a7e09f5a5cf5c119cc8588ed2cf4d1df06b1e8af03a05877c130c304a07dce8221044c8b,
0x1503045c0b6cc457dab0ae99753612c496c608342c487119392339b80de323b6a4befd5a547f048242a60f9ab4b9edf0944d13ec43cd63d15e0740b0370261860946,
0x6913048347e1203592c8260481144,
0x3494a2c99459fed78d737ce8ec7be0588fce53701ac0e99783e3be0981201a2666d4b7cd503f0f5b28cf08c1011,
0x698945932f6a751db2c5fa6d5e472312b9e1e34da7b412a44f9a94be531df0debf56e0d31f08c86c49e964d13229514fad2e78e4edb129a824a32513485310f3595e0740b0370260484ccda96f19e118a,
0x1db3071c11633915034c4b712354a79f3229518ca6e037b4cbf5614ba65d4d849f0b4b9edf0944d13ec43e321a79f129a824a3933ec49e971279344d63d15e0740b0370261864cc6,
0x19f0e723a22d40a37e82dba9596b8b6c44b9cc454e4321e68ce6329b80def6bb6a546813a4874cbb8c54fc28e794c5f0b4b9edf0944d2321a7aec49e964d18fa5bd4fb10fc4a7127a824a33595e0740b0370261863946,
0x33eba2939183a18633db38640cc3407,
0x33fee7d175d1167a2bc0f82201f130eb43f1b411403c9,
0x1a5aec60824f8260488604,
0x346cd02eed265b2b67c2258475ac9e86b03a7eeb2c4c10840820cda2b2114038b,
0x480a7d71358baf1395045d4da0b702e71123d15e0740f821080186069fb84459607c4c10840820c08c3d3881012,
0x9014fae26b1759e8af03e0842000d04403e2603f00f368228b,
0x3409bcd193b74b89edf42c651164a27d190c652891ac0f8ef8ad7ee1100fa0438803c9,
0x1c2aefa16325d4dad6713f791c8c4ec944fa3218ca4d63d01d03e3be30c56bf70884c96581f2108104181187a7110,
0x39f511b611e2735ac83a7eeb2c4c10840820c089b4564038b,
0xbcd409b74b193e27ad6319445e286ea6c6431949ac7a03a07c108400c315afdc222cb03e421020830226d0f,
0x71413237a82bf1452513eb80d60740f8ef8c315afdc2213259607c84204106044e,
0x33fbcad74ddf430a1289f1ac0e8161df034810081c401c6d49,
0xd1bb2b50279f089193d84789cd6b2ea6e29389fef9190d3d71f4b7a9f621f1949ac7a2bc0e81606e1862b4222cb03e42102083020710d,
0x18c9ee9bc4e67f7252321a7ae3e96f53e3595e0740b0ef8ad596260842041060403e1b4564038e,
0x19e1e327a6d713db08daccf98ca22f14d75377c2513e8c8632955314bb8310f358f40740b0370c315a11123acb03e421020830206d0e,
0xc59345ed846dd2b919f2a4f33c8c651173cfd02763edf6f0a629f8a5e28fbe46434f5c7d2dea7d4f3c99f268dc1887c6526b2bc0e81606e1862b42213248eb2c0f90840820cd,
0x3611d55b9f5376e451bb4daa086b03a07c4c96589821008df8a410f8040b,
0xd5734dbbc946fd3773b0e27e896f58a9f58823cc404f673c3d02774dc29be129190d3d71f4b7a9f5c1887c6526b2bc0e81606e15a1109924759607c842040466d4d,
0x35aa901889d3eb528e2ab487e2a3a1469bbe27d4f6929887c947ae4643487f07a2bc6b03a0581b86182415a1109911d43207cb,
0x2c64d34f3dce2af89beb80952261a6263897e253190d893d2e24f268d41251d21fc53477c27d8879e86b2bc0e81606e04c30c5,
0x1c4a6c2a54ffaf1264852975a5c6659a824a3b4b9e251344f8d62c95e0581b8ef8261840786,
0x698945932151c58260486604,
0xd6aa4062274fa83a07c1084001a408e707,
0x389cc5d67a2bc0e80f844408fdc4c39d5646d041acb210228d,
0x35decfeee462875ac83a07c719023f7130ac8da42887a20d6590875e038f,
0x5ba563288bc58de6a04ee9b8c9f1618d375c04a919a5aea51322acff1290fe134b83129a824a3a7ae3e96f6329b127a593474ac57f42c56cd4c4de9a3be13e25310fdf3159358f4578b20740b0370260486d06,
0x69b5b08f7acfb13fa22ee08ca4d60740f8ef81f0882b5023f75646d56590848203ce,
0x5c8ad6711fc59e7878d369ed252e0850c882bcd60749841f1df03e1105681a408fdd591b5596474e]
private def records71 : List Nat := [
0x540c2b702be8512c4563390d2919a44ff8b829e7933e329b127a59347dac5779ad2b15fd0b15b353137a68ef84fb7cc566fd53220af393b685316525134c43f129a824a33595e2c8f40740b0370260481606,
0xe2d3ae0258b5e2cba562bf4f5e846a58989be2533d2c9a35049471f4b7b487f14d1df1be1289f62b78ace21e6b1e8592bc0e81606e04c0905,
0x37c2e0e384cbc8a0390eeac15e591e80e81f042100308e301a4086d40e044210104d,
0x6c231129b56337ac47f02c5bcc89e1e0af8d375ca7b5f8928e90fe37c2513eb8315bc56711dc5b614c43cd65781d02c0dc0995920436a4748,
0xd096d667cc660ef88fe040e8efc7438c069021b575e261f8c8587a100d,
0x37c2debb606498b9990bb415f4d8d027194c6cb061efba00c948c8258b8dd370a7f11f4b7a4a27ceeadc18ade2b3887e23b8b69ac591e8af03a0581b8132b24086d47,
0xe27f4f5c7e71f8c5d77aed36ef25c1567f889a1289f1ac7a2bc5903a7fa0f8ef8c203e0955920473a6d02210858a41cf,
0xd05e897380fa1443d0807105,
0xe29b8a1c6534f5c7d2dea7c6b2bc0e8161df03eac9021b4106b2c8407c01c2b4d,
0x18b6e7a98fc6c48fcf17b63044aef6c237231773227b7ab3e34dd71f804a919a59ea51f13175c57e4d18fa5bda43f8a68ef8df0944d13e7715dd5b8315bc56710fc47716d358f4578b20740b0370265648106,
0x1a59ec60824f8268e88604,
0x74ac5f715fd0b17fc47716dc56ddd5c5669a3be37c2513ec43cf42c8d65781d02c0dc0984,
0xc7e738cc6526b02703e2643,
0xe07f3a2bf19f53637dfd08a4a27cee2bbaba554a26b2bc7a1640e9729df18407c4c01a73a6d00703c27e1f0d,
0x35acc69bae607ee44e8a224ad8c2c09f5e4e1eb528d20ee2db9f8c1e946b1e8af1640e9729df04e3080f81a73a6d09,
0x3409d3d746cd3ef7b6df2f446d817c9e7c314ea2cb5c53ffed93b0a253fbdf6e9a615f8c1e95524e2be9f1290a758405b9f701ac591e80e9fe86e07c77c138c203e068dabaf9a6038d,
0x1be6e7c99d56753cc2f9db9be7ffc92fa16b044a22fc66331892007a737ae9ba486fd5853187a92715f94c7f88fa5bddf0944d13eb8310fb73f0afc60f1813595e0740b0370c203e0686,
0x17e67246b044f198c8e88101114010403c6,
0xf6c7261cb6f5e6158ddcded6225425ce57be1289a5c16e7e15f8c0aed7d2e316eeadfab8879ac591e80e81606e18407d5901c0281009,
0x358dd80220c51d1024872800545,
0xc09f0a4e8b8c7e21eee2e81190e32347ac6b37d2e3176e7e302eeae947a1ac5903a0581b86101f73a1007,
0x359ed2637d5bc44a2687a1ac593750dc0f8ef8c2300e741e0443885b8b,
0x3563ff50a1ac77ce30822de0745,
0x76cacf4deedafd5c65f1955528457e114c0fd40c64f4afe2983e6b7c25134b8310fa8ff0afbe9718db18d4a3d6359d02321c62edcfc605dd53d0d62c95e0740b0370c203ee746,
0xbc5822df522a0694a6a80403f33b656aad62a958dd08b933e1be12970615f8c6d8c6a681190e32347ac6b37d2e3176e7e302eeae3326f5fab8879646b1e8af03a0581b86101f0380f07,
0x14822e90d294dc44ee6f6b1127e5d40b0114c66efd5c99f0df1dd5b8310fb73ea3fc2bf408c868f58d67181b18d4c62f199358b23d15e0740b0370c203e0706,
0x14822e90d294dc44ee6f6b1127e5d40b01147754d62c8f4074f1c1f0c238c810681800445004139c9aa0f4e,
0x34a6df52406d95aaaa958dd08b8cf9bcf15df38cbe33b8cce31b6351eba05f4a6a46b3190e317857d47f6e7dc1933e1be621f8c0bbaa6b1647a2bc0e81606e18407c5,
0xb59889b2ff4a4e323484d8d7d29a94cae4cf86f8eea8a9617f53252ea3251eb0652a7e24294b8ccb38d0a689f5a5cf129887e302af1ac591e80e81606e184e705,
0x619d63df0e581574ac68e8f5190e4831f8bf4e953febc499214a5d6971c686659b4b9e251344fb10fc604f42c8d65781d02c0dc3084,
0x19f5e75165ae20745bcc03670785fc6,
0x1c3370bdcf9f89f1e0559c8e75563dedeb9d4f30c69e4cf849d4d392a513595e3d01d2a307c09c6181e3685bc68024300d9dceb112800f10,
0x1c6367c3a426c69d4596b88d463de9a75030e54531a99346f8df332abb181392fd360a1275347a7a4aea519093294be53145bfa99297585034fc29712513e996534c43f1a53595e2c8f40740b03701e73a5006,
0xd34f0646b347ae356c15f18c0c24ea6c294b89289f4cb29a621f8d29ac7a2bc0e81606e03ce745,
0x1ad57113202949a426c6d00d48c86995c6b6420d3f0a5c6659c99f0df0944d13ec43f181c694d65781d02c0dc0784,
0xd6ab8899000e81f204738ebc5,
0x540a0b7133ba9596b8b6c44b9cc454e4323b6a544defc120bb8c34b4b9edf0944d13ec696e0c43ea3fc2bf1afc604d65781d02c0dc11c4,
0x1a537403e6e321c6c715f3581d3c707c1084020408ce708,
0x150282dc4ceea565ae2db112e73115378e4322fd5eda951fc120b4b9edf0944d13ec696e0c43ea3fc2bf1afc604d65781d02c0dc3944,
0xa81416e267752b2d716d88973988a9c86476d4a8da5cf6f84a2689f634b70547f857e35f8c09bd7eae21e6b2bc0e81606e0381105,
0x6f176327c69cff19118b0ff9ffea49c6d71b3b73d3e25310fdf3267c31af90b1b7c6964157e3181358f45781d02c0dd21dd68450fc0588,
0x889611cad858dc66ea6a8273b0e376895cdf70621f6e7d47f857e35f8c0e36721636f8d2bf07a1ac0e81606e90eeb66a8455965fc9,
0x889611b1974ce163423a293aaa827396db9f51fe35f8c0e36721636f8d29ac0e81606e90e4716597e0f805c9,
0x6f1775358cde9acc3fe763c6fd54db330c6f67b1a47e415049f8c6e4debf57f8df2e0c43edcfc6bf181a5b69a3be080a52642c6df1a5c6cf267c0d63d15e0740b0370221040706,
0xd12b7b2e19b190e16b391cffea0390d64e8b58de322c1425027d79387aba9b8cbc298e09014a4d2db268d3477c5c151fe307524e36b8d9db9e9f129887ef9933e18c0e35f21636f8d29ac7a2bc0e81606e0442085,
0x162b4b20640d82,
0xa05e5902d73aacc3,
0x5da3d1ce9b4114f7c4,
0x140cd5e07a0b41f03a73a1146,
0x9efa6b3fd046fd83,
0x29969ace704183a01c1f05,
0x3251647a39d368acc3,
0x2fefabc0b0131de3303085,
0x5823d1ce9b42651d44,
0x5dd52c8f41851d42,
0xba9a7a0c3368acc3,
0xf88590c28526d03,
0x5e1b3581d1c6084e70232040341fc8,
0xcc8591b42dd2fc3,
0xbc4590c22dcd443,
0x30269e86d02201b07a09dce93227c1f09,
0x5ced2ca699b42fc1f84,
0x3a51647a0c273aacc3,
0x62eb578f473a07c4504436803c6]
private def records72 : List Nat := [
0xc0266b07c04e0fc1d04636830c7,
0x1813cf4044e740f8273684f86,
0x61213d01380f264860a00981591d48,
0x619d3d01e027074309ce9980805fc8,
0x18c84d60362b42,
0xc64e6b01d15a22c3,
0xc6526b01f15a2643,
0x1c48d60863942,
0x1480d608a3942,
0xfe06b0c303a3943,
0xc6726b01f1ca3443,
0x17e0d608a4742,
0xc69a6b01f23a4243,
0x18d64d62aa06c2,
0x1830d608a5542,
0xc6ca6b01f2aa5043,
0x1838d633210c2,
0x1900d60da6642,
0x1498d60de6642,
0xff46b19903a5bc3,
0xfb46b01f3326043,
0x1250d63be10c2,
0x14d0d63be1b42,
0x14f8d63be2042,
0xc286b1df36a0743,
0xdc06b1df03e71c3,
0x1350d643206c2,
0x1240d61028642,
0xe846b01f4328143,
0x1928d5e0589802,
0x193455e058a882,
0x1934d5e4e0a882,
0x1fe15e058b902,
0x1940d5e564b902,
0x194c55e058cd82,
0x1e695e058e282,
0x1957d5e714d402,
0x17c15e058f382,
0x1965d5e738f382,
0x196f55e0590402,
0x196fd5e7bd0402,
0x1e795e0591882,
0x197c55e8c50a02,
0x1986d5e94d1d02,
0x1be15e0592982,
0x199655e0593e02,
0x1996d5e97d3e02,
0xcef27a07e02880c3,
0x69e73582228f15aa204,
0x75c3596881a5944744,
0x69eb358403fd15afd84,
0xd47e6b02703e3443,
0xd4a26b2bc7a39d36808c3,
0x1a99cf473a5f81f0c26ca1006,
0x35399e8e2dce8c2330d985,
0xd5167a0c204e7101f19873a0e8ef4d336a0f0b,
0x1acf4f473a600613670785fc6,
0x3598abcd40130460e01c85,
0x1af24f404ee740f8223680f46,
0xd8a26b02703e71c3,
0xdb9e6b02703e8143,
0x1ba4cd62dc06c128c30b0b106,
0x6ead3581225908a9004,
0x37769acac88380e2101145]
private def records73 : List Nat := [
0x1bc2cd6186118380820873506,
0x378b9ac1181210801c0b01f2b208a0589,
0x6f8d359590140fd1d0112ca080b108,
0x37ce9ac0f80a0421002580d07e08022c9,
0x37cf9ac1f84009615af785,
0x37d09ac77c0d20236a7105,
0xdf4a6b01b8e92183,
0x1bea4d630011c1d17f078d406,
0x1beacd63be1b81f16e2fc7106,
0xdf666b07c20e2015900e2111d07,
0xdf6e6b1c63be0e80d1c536a0387,
0x6fbf3581d39d0840384c01a2640f03e08036825cc,
0x37ea9ac0b0371df0393505,
0xdfe66b2b208ab103,
0x1ad67203c93703f722745c7b7aca11e90c98e125ca09c0f9c673a0880d01075a0f159487028038e,
0xcf638dfe50b900dcdf8dce5073b0f5990de43b857cff78dae367931e35f8c0e43390ae21fbe64d91a83a0581b80bab290e6d47,
0x38c8e50f8eae1eb944e45790ed49390fd8d8e1a8273fde36b8d9e4c790ce42b887ef993646a8a4e5b8d2e4a38d7e3030903a0581b81101756521c7,
0xe503420e7c5fdce8b02ae4034d8e3ab8f6e307524c240e82108004e07dce8220340f15948601c6d0d,
0x727f9d8728dc857219c8741d1df04e07dce82203405c1e2b290c038c,
0x6c239ec70b1ca17201c6e444c86d8cc3d728fca2f1b5c6cf263c867215c43f7cc9b23590b1b7c87ec6c70d41345272dc697251c6bf1810740b03702202eac86,
0x3737e5073aacec390ddd338ece5238d2e43b887e15f8d7e3020e81606e04405c5,
0xed93a8ef587fe4026f6373941e43774ce3b3be643b887e15f8d7e3038d9c858dbe34a0e81606e02cacc5,
0x393ab19bd64db87fc82b900e37390def990ee21f931e35f8c0e36721636f8d2e43f63638794ae5260e81606e0446d45,
0x67b7a6e7203c936723c0fd40722745c64728dc7571edc97f0f5ca5e12ca57293c87ec6c70e90c8af1a5c946a49c6d71b3c98f219c85710fdf326c8d7181c6bc1d02c0dc0884,
0x38dce437903e4a63265338dae367931e35f8c0e43390ae21fbe64d91a83a0581b83,
0x540c2b702c9d512c817221080c882bf207190da8235128104c0d03be7108,
0x38ebe2e7891a81838e53aa92ed3cfd0274d4dd3790de4878e6c7d91ce40b910e497267e44f9118418fbe8064415f930e4a3845e40e3203a0586d41182708477c7,
0x36dfa80260a89922c0e8cc43d300718ef4d56ca3389,
0x3e3616b92391014e4b3812240860e28a6542721bd4c5de9f5864622a2648b640b904991057d5d846537930e4a3845e40e3203a0586d41182773a7787,
0x1ca7f2150740b0da82304e77c6,
0xe147854821838e542725317559e5475811d952e4a3930d5d918e46a2a2648b61194de11664415f9038c80e8161b504609c5,
0x7071ca77123c7fd5290a79fc78721dc86ec2ac2985c5772a73231f7c88e0afc22f24bc81f205d0020193231933f2271513245b08ca6c1d02c36a08c4,
0xd3774dacec2084e47838a080e8da8c338c9046843f21033c9,
0xbc963ed377814e5aa0099955e40664025057a0948ce3ff8fdcf0f74cc8590ee0978f0e9961623b4c2e2bb918e46b9158a89922d846537954e42b90ce4360e8161b53be0985,
0xc82b90182703e4243,
0x34f6824fddcf63611e1caf2655e9841104204e0f40f81448cac89,
0x69edc99f0ffb0ae99cac67874129bb9cb6a0c89454c2329b131e4cabc1d02c0441080e02719c0401e81f02830cc,
0x345eaa546ecf57794df2f7b6d851f8df13495d8d6247e73e1e43f8f9b19926b580964defddb2d3d8e4ab6119c98f3e4af8ebe566f2655e31581524e36b8c1e4c7913e463297e45f93646b4864562a2648b55d846536262800e8160220842000e02719c1903e01007a07cd,
0xe3cf21636b47fd21363643f872e3f7a6529f95ad8bfbd2a91d6046464d91ada591e8a89961194de55390ae42f90ce437956898a003a0586d4ef9c619d0fc7,
0x3872bf477bde3cf8f0c8561636b47fd2136364d91a8a89961194de42b90ce3f60e8161df04e7181f04008a8609,
0x33ffce5a3163cf415d81872cd862651eb90382719d0f822bad73a0f47,
0x374ce4d2c6634f4dde4eb6dda09bd1c9760e1ff4c5c85396e4622a2648b55d8465378fd82520ae40395de363931e9991a90174de43f95ca8026643390de42b057e56f95683a0586d4ef9c619c30c7,
0x72553931f1c95f2bdcaef1b1203263ba6f4cc87f2b982bf2b75004cc8c7235c2329bc857219c86f2ad0740b0da9df38c3386,
0x347ac0ab903e402088138415641145,
0x37c4df0e3d3c7e3614f8f47fe3236347e7e364ef90fe3e73b0a25524e3077c2d8fb4a7e5833a9e6192de3cf92be36b918e4d91ada591e8a899655390ae42f90ce43757655b8465378ebe49395e57e0e8161b53be7181e0c207c8109,
0x1c87f4ca42726379e1084001c04e8146,
0x37e9e3c33ebbf46cb6f51d0f80865875761194de58b956e43790ce42b91a83a0586d4ef9c60783087,
0x1aade429f5f1fb65ac7ddea3a1f0101513245b08ca6c1d02c36a600e303c1860fc8,
0xe3f74a7e65928c4d0841b04001c04e3447,
0x222537ec65d3393fe0171d643ee45a1b3b0d8d858e1ff47f8252164038fd8a8996553962e46b964d5d846537391e597956e43790ce42f90ada591ee57f96383a0586d4ef9c60781147,
0x1b0b265c3fc12a6e7149a7b7c69e1f247232abc0a761a9272af322c7da53e0afcb36723c6d72c9cb1f225c9854abb08ca6f2c5c8d72cbcab721bc867217c856d2c8f72bf0740b0da9df38c0f06,
0xa29967e57f965e55b90de43390be42b69647a0e8161b53be7185,
0x4d2a47e9c190a72dc79f1b51884cb01e4c39514c8af26c8d454c2329bc7ec129057201a3d72070740b01104210009d020d008a0f4a,
0x726dba6688bc69e8bfb6ed523927a7a62e429cb72311513245b08ca6f1fb131400740b0c0045210a544c03c19c30ca,
0x27264ab92be3e396ae36aa0099918e4d91a8a95761194dc82b90083a058108400274081154a898078338b,
0x38d3dfa78f0bf463e636b8f3e583425b58bb632358de4ef8ebe4d91a8a95761194dd1eb90383a0580882108004e8102281b078308b,
0x71a79d56e99a6fe9c1cf8d2c33691fc2c698b90a723cb672d7cb4e719b123f304b24fc8071fbd32815a53f21dcb472cbcb16aecab721bc867217c857227c8c7235c8ae3ec8e6d2c8f4544c916c2329bcaa41d02c36a77c4,
0x688bae067199054128fce9edc92e7899e771fdc7e732c9472c1c4cf3eba6596b8adc37227ff80a76cc0a76144810b17f225933f227a67f23d202e29caa4deca84e4a62f231aacd327ced16b68c8eac05432300dcb6f08ca6c1d02c36a0f04,
0x69bfba673e63df077c1a702720d279291fa076719905412a7963f3a7b724b9e2679dc7f7225c8e722b933f227b8a72a9c9471f9c7ef324532ddca84e4a62f231aacdf3b45ada332300da67c8e15132c2329bc8f6b0cb6c1d02c36a30c4,
0x1c1a47c04308ca6eb0cb6c1d02c36a0fc4,
0xcf73841e3cf92391854ce57970e5bf8fce65928a2996ee54272191559d3174cfdb46f9de01b5811d96de46391ae47b4864562a2648b61194d83a0586d43,
0x33dce1078f3e48e46153395e46b486457928ce4b8fce658e9e1194d83a058308ef0cf1a20f87,
0xe0d23e0218465360e8161de0480fc5,
0xed96e1e0e28a65cb973e5426f1c9559d317918a2d6cad5d8e99914d791c9963b79718a98465360e8160c23bc0905]
private def records74 : List Nat := [
0x2895ec7838a299509c94d6a642a1f2e8b1900e8cc1de38d0fcc04be6a03409,
0x6e6f1f010cb972ebca84e4a6b4f97c7871dfb0b2e9322aea6bed95c74c8e1513245b08ca6f1dbcb8c1d02c1847784,
0xe3f74a9e65928c4d850108360801a209c7,
0x1c786c2a61715d15132459c59981840984,
0x6909c87f1b5a6571d1cb047c7f1dfa3c9b2351532f1c2329bc8c464c81e953c8671dbcb8f217b4b23dc8572ed0740b06135003c0f06,
0x34cae43f8e8d213872e5a79798c9903d2a791ae5df978e1194de46390ce42f90ae5db8ede5c769647a0e8160c26a00785,
0x17e8d141f04cc6d7187c87ec6ab1f263c8772f5c8af26c8d454cbbf2f1c2329bc8c7219c85f215cbb71dbcb8ed2c8f41d02c184d404,
0x1c69d141f04c0746006816f6ce0fc6,
0x721fa656909c98f1b5c9b2351532f9bf4f1e1cbdf2efc867217c8572edc76f2e3b4b23dabb2f1c8c708ca6c1d02c184e704,
0x7191c9de7c7c61ea49c98e953cb06755b6de753cc322bc75ce4cbe6fd3cbbf219c85f215cbb71dbb4b23dabb2f1c8c71e71e9e92bc94f2fbcb8ec2c7872f74ca52fc8bd1615308ca6c1d02c1845f84,
0xd2a792fe1cb92de5fb929e3cf97ddfa78f0e5ef5765e390ce42f90ae5db8ede46369647b84653797183a0583083,
0x16b256a12f1e3c92c0c64576a4268f5c9df21fc8169a7c3971d584a539b456409c4039d03c0f48,
0xbccdd2d03b5c6c7e34e4decaa03f32d656374f2e3238c6ce33484d8d47ac7e793be43f902e17b4d3e4a78eac1194ea3cda13204e201ce81e078110b,
0x2d63f3358de3236364ef90f8228e80f02014040806c7,
0x71c9c9c7273b1288bcb5f305a3d7207cb071d5c94c4c9c8f0b190854c2329bccb1fb6b18ca6de9bf34a415c807285cc0f30184a4cfc89f243c8e71d9cbff2e30740b013842100e740f204028260a,
0xe39340ce3eb927bfd368201ce81e03a2b47,
0x1c3373e9c8f307cb5e719b123f3cc274ccc172358fb1d5cb07253cca42c7ee8f5c81f303cc0612c7672ffcb8e4cfc89f243c8e41d02c04e1084039d03c8108,
0x34dfe7d858e19b391e5ab38cd891f9e613962e61669482b21665942e4038fde607980e46b921c99f913c7d91c8a90963b397fe5c75761194d83a05809c2108073a0787,
0xe323946ce8b982e3ab0963b397fe4c787ae4bf524e3db986e4a797183a05809c2108073a1007,
0x1c2eeac7b1810c87d5495b24dc9f6b5981554072330fc7b6a49c97f0f5cabf261c98f30dc757253a4322bc2329b84b1d9cbff2e30740b013842100e746,
0x15531eb0431b5c987263c9b23515308ca6f2e3cbff3110740b01384210007c6,
0xe3df8c6cf8b7c48ecb34d88973f9e38b36fcdba651b2d7145be3e636b38cd2136351eba047e790fe40b8f9d32b989e62393646a2a4258ece5ff971d5d8465360e8160270842005,
0x2aa63d6080a9846537971e5fe0e81602738c0fc5,
0xc0ab4f6ce833c4e1078fecf7383ee13b9964a3863e58392280e43f32d6089912d21915e1194d91c105213910e3ab854e62f27643398ae46b0963b397fe5c60e8160270848085,
0xd37ef25a1b20a825882e1df926a258f1e49924d818c8d21915cad3dce17b92fe1cb58de633484d2d21064434d1e4864763ab0963b397fe5c7854e62f27643398ae46b267e44e0e8160270845005,
0x76cc1dee3337b3ea076949aace745c3bdc8c817083a3d4231cc6e719a7963f3c2f67b9c97f0e595ab1bcc66969c7570a9cc5e9090824e23b221c867315c8e64cfc89f26c8d690c8ae9a3c90c544c91684b1d9cbff2e3abb08ca6c1d02c04e1084,
0x3878db9b851c9d9953bb90ae3f398ed5d84653797f83a05809c3,
0xd096d6088c664fb4dda09901cf0e09609748ce3ab929e2bf396a802660e2aa64570963b34a8aed4d4e23b921e44763520b971e3ff90ed29f90be4338fee3f38fdc8597fda591ee0a36122c990a98aee63f846537918ccab92283a0587143,
0x682d9cb5401870f41f0680fc3386,
0x1b08c44a6d6b1b9c8d14cc8f203c93678704b04ba4671d5c94f15f44b9c043321c7ff223322c6a53e951a6a6905c867217c7f71fbc7e705190ac2c47715dcc7e12c7672ffcb8d164c854c2329bb4a909957243c8f722bc9172310740b02,
0x1ad671e9c80f24dc80690c0ff22dc94f1c7c57f223a5d7221c87f08c83720bc5ff2f1a23247c77cc4c8cf1e156a9a3c9071d74433257201d03e0820984,
0x37b2e3e647649b8cad6b381fe4bf909e55f8c1e3d385fd21960e45b929e38e62510cf5307919e3c2ad224e44e56880218402d38833c13842332e747,
0x38dae4f3909e4c68a52eb977e4f790ce4d854e46f994e11906e3c3923e3bead5a591fe3b662664f395a219928200e8e20cf0846645,
0x6995c87f263b1b1b5ab1f219c9b0a9c8dcc4cc943c30405407471013842330e706,
0x390cdec7981e1073dce3bf8f0ab5920e3ae8855d91de39348645b8e3c99f914c5b744188cf664a0e83f10727e09ccc39d0880789,
0x363643f563e49b5ace5d781fe1eb957e4a3997d21960e45b929e38f996d5d995e3be6263c2ad07868939192664f395a219928200e8e20cf87e1085,
0x1cbaeaeccb215c82f1f9ccc71df3131e15683c3cc9e72b4433250401d1c419f0fc4,
0x37b1d5d90ae4178ef9898f0ab488664a0e83f02707810c5,
0x3567e58390ce42f929e38f7b1e65b57665799acd87999e64f364ce578ede3be6263c2ad2219928208903a38833c3,
0x3910d8d980e4bf929e38f4d7bf8f996a642a63c2ad64838eb9918bca8199be3b6881899928200e8e20270846605,
0xe17f92fe3979299894c1e4678f0ab488664b8403a07c09c2119907ae747,
0x32b5c67909e4c74fed2ea2264f790cce8b854bf2f91bb3d8eba21923e3bead1899928208928199be41b8466720e8e2027084e705,
0x8892b4e8b719e3db909e4c7591d3fb4bab3d923e3bead0208928199be41b846673929e67a62664a0e8e20270842005,
0x1a88c8e9600c8500f83407e0807786,
0x6919c8b71c7c57f223a5d46404b21fc23207c80717fcbc6acfccff219c85f215cd04c8c5e540ccdd12e7010c76f247c77cc4c8cf1e156a9a3c9071d74433250747102,
0x3737e42790ed3fb4bae11923e3bead189992e68790ae42e0e84017f3be6645,
0xe4bf929e36b35dd58f930e4c662642a2a65e3919e3c2ad22199283a07c200ef99807a07c7,
0x6c07e5e8f5c72f207a54f3477f1f2f1cd17217c8571d7c8cf1e156ad2c8ff1db443309d973433133250740f84007e08077c6,
0x3425e322bb6413931d3634d3e40f902e1af7aec9d4d7d336474b0066693920e3af91fe3b688189992e6860e81f0800fc1005,
0x69a7c8171fba3d732c946c0c1c6f5da6be4e23a580331db313241c75d10cc973430742006793f04e7786,
0x5147e8f2efcd17217c85734dcc9f2450334bcc2765c7855ab4b23fc76d10313325cd0c1d03e1001f84,
0x1a4271b5c87f26a657237c71f2c1193207a54ed2c8ff1db440c4cc97215c85c1d03e10077c1384108c0788,
0xe38f8e7e4d34d8e4ef481b1958dcad957e4c3931e6a2990a98ebb599a7b908a281977e42f90ada591fe3b68818999283a07c200ef8270826607,
0x1c71f15fc9a69b1c9dd8cac6f2afc98e975c23353451407231d7c91f1df569accd3f2efc85f215b4b23fc76d103133250740f8401df04e1046,
0x3916e30f8e3e2be62221992e42b93183a07c200ef82703e0687,
0x1c9b19fc8df33bb1b305c87f357a3d464c81e931393261c98edebcc02f1a7f6975cd1708c75f247c77e983c8cf1e156b2efc85f215b4b23fc76cc49caf3554433250740f8401df04e6646,
0xd2138dae43f93532b91be3974a9e68efe38a99ace6ab8f0ab569647f8eda2062664b90ae42e0e81f0803be09c5,
0x1a46412c8b7201c94f1c7a4c715f393223b7af30a5d672bc87f345c23327c5ff2f1cd6f217c857247c77cc4a68f241c75e983c8cf1e156910cc941d03e10077c4,
0x1c2a7237ccef20bbd769af93a99b23a58c8ff1db3100c443325cd0c1d03e3bc6644,
0xe499a6def6070dcdf9759f2f5722d9afc9d4d7d336474b00666bb8efe3c2ad647f8eda2062664b9a183a07c2003,
0x7083a427b9c8b71c7c777205a3d6c0c90189c7e6f7bc797099ccb2510386e6f37b2eb3e5ef5da4264eab916a6bf17fcd7c8e9600cc887219cd871dbc77cc4c7855aa68f241c75d10cc973430740f82,
0xb2c811d5c8b63bead1883e66c71d49d8bfe4434d1e4838eba21992e4339a183a1026603,
0x7059c23365c94707193a9afc5fc8e9600cc887219c76cc4a68f241c75e983c8cf1e156910cc973431333630742042,
0x1659023ab916c8372efc1c63a8b564ea6be99b23a580331df56ad2c8ff1db440c4cc973431307ccd8f3670747782]
private def records75 : List Nat := [
0xa29977bf47978e68b90be42b9b4e6ce3e0999b1da5919e47f8f0e3b6ad22062664a0e81,
0x694fc7f71fb90ad2aadf23d4431e1bf4ce4bdeedeb503215c85c544c9161f33010077ccc17e03c3386,
0x38ede3fb90de597977e42b90be64200ef8271a31345,
0xe3b68818991fe47b1881,
0x36966e31301,
0x34d3e3ff8fde48220068c740343945,
0x156b1e1c8c725dcbc5164c8130c208c6604,
0x34bae48f90ae42e200ef86e03d2f85,
0x6995c8dcfd3c56f379c85721fc5fe9a3c9071d710077c130c20dc0786,
0x7283c8455a37b27bdb0108592cc84f21dcdef08cddc34cdd721fc5fe9a3c9071d7cdbf36bcdcc401df1a23084,
0x7283c844dec9ef6c042164b3213c87708cdacef82c33207c4,
0x1c3df137c86e42a5c7095cdff08c857217cdbf245a60f231a68f24344337dcdcc401df1a26644,
0xd29f8fee3ff8fdc858aee703918a219bee6df90ae42f9b98803be3443,
0x1c7f74c90b11dc577235c8c510cddeae85b36dc856e4ce0c54cdac401df3300784,
0xdbd70b1c95753178ae8982a2648b66d6338cc0687160905,
0x1a5471fdc7ee42ce1cc8c8c7323443215c85c4cb93383e71124b321dce17373cdac401df33030c4,
0x37e9e3c2725ef76f5c2d5766ef9c4f3896643b9c28a8262817267079b58803be6603,
0x6971c91721156b215c85f08ce2c401df03c5bc4,
0x34b8e48b90d9898efe71b9bce42b90be119c58803be0783,
0x1c9ed5a8592ccdff213c87738fc2338b132e4ce0f36b10077c2,
0xc2c9eed5c8b641b977e3f3995c9703a24082586449d4d7d3378efe3b688188064b04767239b5e6e79b88802dc0b43,
0xd617ace3be6f27bbb642d575bc28b0208966d6778b702c3886605,
0x384be65928dc97039914cfe01b580192c11d4c1e46208641b84672b9b5e6e2778b702c3886d45,
0xc2d909d6474bae3bf9cbe11906e4179caa24086723922e7279b58802dc7103,
0x6deb393301f2e4eda16c7ff1fdc81f21390864a5d71dbc16f1dfac308c83720ba67e99bb7864e4b3399c9173930325823b391cdaf3711005b82,
0x1b7ace4b93b6cc07cc7ff20785a42193213c76f05ba5c6b0c84708c83720ba67e99bb7840c9608ece4724556b39bcdaf3711000982,
0x1c846fd3aaf726b390deb7af0d5db2e485b251c2bc0c9608e56b39b0439c4b24ece77391cdac4006c0dc07c4,
0x1a5c7211c82f24556b39bce7c4006c0dc6644,
0x137b6caace16b0aae4580c9608e56b39b0412c93b39dce4736b1006602,
0xe41b9d09991001b83,
0xe74b8467462001,
0x390ce74e77c1,
0x3910e74e8641,
0x206675211c1,
0x32c67521c41,
0x247675220c1,
0x210675608c1,
0x76c1f12c37a1693aab3b68ede1b095a45b36bcea73afcec73ad3305bc2,
0x52c93b395b7873b5cdaf3a93300b02,
0x3b60210b2586f55d271f2f9bbe3be881899dbe76a8b66d79d4e75a6601,
0x3905e77210c1,
0x3906e7721b41,
0x38467721bc1,
0x7097ccb251b92e070412c3224ea60e9afa66f233c76f1e1440c4cef73bfcdaf3b1ceb73afcea73712dc0b42,
0x3701991215c0f86adc9990209649d9d8e7539d6e75f9b582c04e3903,
0x7b63931fdb7ae8e9b9216c9470afc2571fbcf0f9c0412c93a983c8c73bfceef3bdceb736bcee73a905809c2,
0x35860b74cfe78b9d4e75b9d9e7639d7e6e20b01,
0x2ad678e5bc1]
private def rootRecord : Nat := 0x1cf073c9cf1c0
private def clauseLengthBits : Nat := 6
private def hintFuel : Nat := 165

namespace Cert

noncomputable section

def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

theorem litVal_neg (a : Nat → Bool) (l : Nat) : litVal a (neg l) = !litVal a l := by
  have hn : neg l = if l % 2 = 0 then l + 1 else l - 1 := by
    unfold neg
    cases hb : Nat.beq (Nat.mod l 2) 0 with
    | false =>
      have h1 : ¬ (l % 2 = 0) := Nat.ne_of_beq_eq_false hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; rfl
    | true =>
      have h1 : l % 2 = 0 := Nat.eq_of_beq_eq_true hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [hn]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h1, h2, h3]
    cases a (l / 2) <;> rfl

inductive Trie where
  | nil : Trie
  | node (v : Option Nat) (l r : Trie) : Trie

namespace Trie

def get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

def set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

def All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases h0 : Nat.beq k 0
    · cases h1 : Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩

end Trie

theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_and x y l

theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_xor x y l

theorem bit_zero (l : Nat) : bit 0 l = false := by
  rw [bit_eq_testBit]; exact Nat.zero_testBit l

theorem bit_pow (u l : Nat) : bit (Nat.shiftLeft 1 u) l = decide (u = l) := by
  have h : Nat.shiftLeft 1 u = 1 <<< u := rfl
  rw [bit_eq_testBit, h, Nat.one_shiftLeft, Nat.testBit_two_pow]

def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

def stop : Cont := fun _ _ _ _ _ _ => false

def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks

def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def fuelW : Nat := 1024

def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))

def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0

def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

section Soundness

variable (a : Nat → Bool)

def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true

def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false

def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail

def HintInv (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)

theorem witness_U {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩

def Good (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q

theorem stop_good (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop])

theorem tokenStep_good {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep k x) := by
  intro db id mode C F P hdb hinv h
  change Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P 0)) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x 0))
      (k db (Nat.succ x) false C F P) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h
      exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    ·
      rw [hP] at h
      change Bool.rec false (k db id true C (setBit F (neg x)) 0)
        (Nat.beq P (Nat.shiftLeft 1 x)) = true at h
      cases hu : Nat.beq P (Nat.shiftLeft 1 x)
      · rw [hu] at h; exact absurd h (by simp)
      · rw [hu] at h
        refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
        obtain ⟨hF, hPw⟩ := hinv hC
        rcases hPw with hP0 | ⟨w, hw, hwv⟩
        · rw [hP0] at hP; exact absurd hP (by simp)
        · rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact hF l hl
          · rw [litVal_neg, hwv]; rfl
    ·
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
            (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
        cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
        · rw [hU] at h
          refine hk db id true C F _ hdb (fun _ hC => ⟨(hinv hC).1, Or.inr ?_⟩) h
          exact witness_U a (hinv hC).1 hD
        · rw [hU] at h

          have hCsat : MaskSat a C := by
            apply Classical.byContradiction
            intro hn
            have hC : ∀ y, bit C y = true → litVal a y = false := by
              intro y hy
              cases hv : litVal a y
              · rfl
              · exact absurd ⟨y, hy, hv⟩ hn
            obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
            rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
            exact absurd hw (by simp)
          cases hC0 : Nat.beq C 0
          · rw [hC0] at h
            exact hk _ _ false 0 0 0
              (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)

theorem runS_good {Q : Prop} {e : Cont} (he : Good a Q e) :
    ∀ toks : List Nat, Good a Q (runS e toks)
  | [] => he
  | x :: xs => tokenStep_good a (runS_good he xs) x

theorem runWord_good {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good W M hk fuel _) _
    · exact hk

theorem runW_good {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => by
    have h := runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good he W ws) fuelW w
    exact h

theorem clauseSat_of_maskSat {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mp hl, hv⟩

theorem maskSat_of_clauseSat {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mpr hl, hv⟩

theorem verify_good (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
  intro db _ _ _ _ _ hdb _ h
  induction B with
  | nil => intro e he; simp at he
  | cons e es ih =>
    change Bool.rec false (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false ih (entryIn db e)) es) (entryIn db e) = true at h
    cases he : entryIn db e
    · rw [he] at h; exact absurd h (by simp)
    · rw [he] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases e' with
        | nil => simp [entryIn] at he
        | cons q lits =>
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true
            at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => by
    unfold loadB
    apply loadB_all es _ (fun e he => hB e (List.mem_cons_of_mem _ he))
    exact Trie.All.set 64 _ ht (fun c' hc' => by
      cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self))

end Soundness

theorem check_sound (F : List (List Nat)) (fk toks : List Nat) (h : check F fk toks = true) :
    ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runS_good a (stop_good a False) toks _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkW_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : checkFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runW_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : checkSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runW_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

theorem checkLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : checkLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

def unpackWord (W M fuel w : Nat) (rest : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => rest)
    (fun _ ih w => Bool.rec (Nat.land w M :: ih (Nat.shiftRight w W)) rest (Nat.beq w (nat_lit 1)))
    fuel w

def unpack (W : Nat) (words : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ ih => unpackWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) 1024 w ih)
    words

def decodeF (toks : List Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) []
    (fun x _ acc =>
      Bool.rec (List.rec (motive := fun _ => List (List Nat)) [[x]] (fun c cs _ => (x :: c) :: cs) acc)
        ([] :: acc) (Nat.beq x (nat_lit 0)))
    toks

end

end Cert

open Cert
noncomputable section
private def keyAt (i : Nat) : Nat :=
  (hotKeys[i/32]?.getD 0 >>> (13 * (i%32))) &&& 8191

private def unitIndex (m : Nat) : Nat :=
  ([1024,512,256,128,64,32,16,8,4,2,1] : List Nat).foldl
    (fun (i, v) w =>
      let q := v >>> w
      Bool.rec (i+w, q) (i,v) (Nat.beq q 0)) (0,m) |>.1

private def withUnit (k : Cont) : Cont := fun db id mode C F P =>
  Bool.rec (tokenStep k (unitIndex P) db id mode C F P) (k db id mode C F P) (Nat.beq P 0)

private theorem withUnit_good (a : Nat → Bool) {Q : Prop} {k : Cont}
    (h : Good a Q k) : Good a Q (withUnit k) := by
  intro db id mode C F P hdb hi hv
  unfold withUnit at hv
  cases e : Nat.beq P 0 <;> rw [e] at hv
  · exact tokenStep_good a h _ db id mode C F P hdb hi hv
  · exact h db id mode C F P hdb hi hv

private def runHints (k : Cont) : Nat → Nat → Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      let m := (w >>> 1)
      let key := Bool.rec (keyAt (m &&& 511)) (m &&& 8191) (Nat.beq (w &&& 1) 1)
      let tail := Bool.rec (w >>> 10) (w >>> 14) (Nat.beq (w &&& 1) 1)
      Bool.rec (tokenStep (withUnit (ih tail)) key) k (Nat.beq w 1))

private theorem runHints_good (a : Nat → Bool) {Q : Prop} {k : Cont}
    (h : Good a Q k) : ∀ n w, Good a Q (runHints k n w)
  | 0, _ => h
  | n+1, w => by
    let m := w >>> 1
    let x := Bool.rec (motive := fun _ => Nat) (keyAt (m &&& 511)) (m &&& 8191) (Nat.beq (w &&& 1) 1)
    let tail := Bool.rec (motive := fun _ => Nat) (w >>> 10) (w >>> 14) (Nat.beq (w &&& 1) 1)
    change Good a Q (Bool.rec (motive := fun _ => Cont) (tokenStep (withUnit (runHints k n tail)) x) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (withUnit_good a (runHints_good a h n _)) _
    · exact h

private def runLiterals (k : Cont) : Nat → Nat → Cont :=
  Nat.rec (motive := fun _ => Nat → Cont)
    (fun w => tokenStep (runHints k hintFuel w) 0)
    (fun _ ih w => tokenStep (ih (w >>> 11)) (w &&& 2047))

private theorem runLiterals_good (a : Nat → Bool) {Q : Prop} {k : Cont}
    (h : Good a Q k) : ∀ n w, Good a Q (runLiterals k n w) := by
  intro n; induction n with
  | zero => intro w; exact tokenStep_good a (runHints_good a h _ _) 0
  | succ n ih => intro w; exact tokenStep_good a (ih _) _

private def runRecords (k : Cont) (rs : List Nat) (first : Nat) : Cont :=
  List.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun w _ run i =>
      tokenStep (runLiterals (run (i+1)) (w &&& ((1 <<< clauseLengthBits)-1)) (w >>> clauseLengthBits)) i)
    rs first

private theorem runRecords_good (a : Nat → Bool) {Q : Prop} {k : Cont}
    (h : Good a Q k) : ∀ rs i, Good a Q (runRecords k rs i) := by
  intro rs; induction rs with
  | nil => intro i; exact h
  | cons w rs ih => intro i; exact tokenStep_good a (runLiterals_good a (ih _) _ _) _

private def literalExpr (es : List (BoolExpr Nat)) (l : Nat) : BoolExpr Nat :=
  let e := es[l / 2]?.getD (.const false)
  if l % 2 == 0 then e else .not e

private def stepExpr (es : List (BoolExpr Nat)) (p : Bool × Nat × Nat) : BoolExpr Nat :=
  .gate (if p.1 then .or else .and) (literalExpr es p.2.1) (literalExpr es p.2.2)

private def appendValue (es : List (BoolExpr Nat)) (p : Bool × Nat × Nat) :=
  es ++ [stepExpr es p]

private def initialValues : List (BoolExpr Nat) :=
  .const false :: .const true :: (List.range inputCount).map .literal

private theorem initialLength : initialValues.length = inputCount + 2 := by
  simp [initialValues]

private def values : List (BoolExpr Nat) := program.foldl appendValue initialValues

private theorem values_extend (ps : List (Bool × Nat × Nat)) (es : List (BoolExpr Nat)) :
    ∃ tail, ps.foldl appendValue es = es ++ tail := by
  induction ps generalizing es with
  | nil => exact ⟨[], by simp⟩
  | cons p ps ih =>
    obtain ⟨xs, hx⟩ := ih (appendValue es p)
    refine ⟨stepExpr es p :: xs, ?_⟩
    simpa [List.foldl_cons, appendValue, List.append_assoc] using hx

private theorem value_at_step (ps : List (Bool × Nat × Nat)) (es : List (BoolExpr Nat))
    (j : Nat) (p : Bool × Nat × Nat) (hp : ps[j]? = some p)
    (hl : p.2.1 / 2 < es.length + j) (hr : p.2.2 / 2 < es.length + j) :
    let full := ps.foldl appendValue es
    full[es.length+j]? = some (stepExpr full p) := by
  induction ps generalizing es j with
  | nil => simp at hp
  | cons q ps ih =>
    cases j with
    | zero =>
      have he : q = p := by simpa using hp
      subst q
      have ⟨t, ht⟩ := values_extend ps (appendValue es p)
      simp only [List.foldl_cons, Nat.add_zero]
      rw [ht]
      unfold appendValue
      rw [List.append_assoc]
      rw [List.getElem?_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq]
      simp only [stepExpr, literalExpr, List.getElem?_append_left (by simpa using hl),
        List.getElem?_append_left (by simpa using hr)]
      rfl
    | succ j =>
      have hlen : (appendValue es q).length + j = es.length + j.succ := by
        simp [appendValue, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      simpa only [List.foldl_cons, hlen] using ih (appendValue es q) j
        (by simpa using hp) (by simpa only [hlen] using hl) (by simpa only [hlen] using hr)

private def valueExpr (i : Nat) : BoolExpr Nat := values[i]?.getD (.const false)

private theorem bounds : program.zipIdx.all (fun (p,j) =>
    p.2.1 / 2 < j + inputCount + 2 && p.2.2 / 2 < j + inputCount + 2) = true := by
  decide +kernel

private theorem exprCheck (p : Bool × Nat × Nat) (j : Nat) (h : (p,j) ∈ program.zipIdx) :
    valueExpr (j + inputCount + 2) = stepExpr values p := by
  have hr := List.all_eq_true.mp bounds _ h
  rw [Bool.and_eq_true] at hr
  have hi := value_at_step program initialValues j p (List.mk_mem_zipIdx_iff_getElem?.mp h)
    (by simpa [initialLength, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr.1)
    (by simpa [initialLength, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr.2)
  have hh : values[j + inputCount + 2]? = some (stepExpr values p) := by
    simpa [values, initialLength, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hi
  simp [valueExpr, hh]

private def nodeCode (j : Nat) : Nat := 2 * (j + inputCount + 2)

private def nodeClauses (j : Nat) (p : Bool × Nat × Nat) : List (List Nat) :=
  let v := nodeCode j
  let l := p.2.1
  let r := p.2.2
  if p.1 then [[v, neg l], [v, neg r], [neg v, l, r]]
  else [[neg v, l], [neg v, r], [v, neg l, neg r]]

private def f0data : List (List Nat) :=
  (program.zipIdx.flatMap fun (p,j) => nodeClauses j p) ++ [[2], [output]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem exprRoot : literalExpr values output = formula := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem exprOne : valueExpr 1 = .const true := by
  decide +kernel

private theorem litEven (a : Nat → Bool) (v : Nat) : litVal a (2*v) = a v := by
  have h₁ : 2*v / 2 = v := by omega
  have h₂ : 2*v % 2 = 0 := by omega
  simp [litVal, h₁, h₂]

private theorem expr_lit (a : Nat → Bool) (l : Nat) :
    litVal (fun i => (valueExpr i).eval a) l = (literalExpr values l).eval a := by
  by_cases hp : l % 2 == 0
  · simp [litVal, literalExpr, valueExpr, hp]
  · cases h : (valueExpr (l / 2)).eval a <;> simp [litVal, literalExpr, valueExpr, hp, h]

private theorem clause_ok (a : Nat → Bool) (j : Nat) (p : Bool × Nat × Nat)
    (h : litVal a (nodeCode j) = (if p.1 then litVal a p.2.1 || litVal a p.2.2
      else litVal a p.2.1 && litVal a p.2.2)) :
    ∀ c ∈ nodeClauses j p, ClauseSat a c := by
  rcases p with ⟨o,l,r⟩
  cases o <;> cases hl : litVal a l <;> cases hr : litVal a r <;>
    simp_all [nodeClauses, ClauseSat, litVal_neg]

private theorem model_exists (a : Nat → Bool) (h : formula.eval a = true) : FormulaSat f0data := by
  let assign : Nat → Bool := fun i => (valueExpr i).eval a
  refine ⟨assign, ?_⟩
  intro c hc
  simp only [f0data, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with hc | rfl | rfl
  · obtain ⟨⟨p,j⟩, hm, hc⟩ := hc
    have he := exprCheck p j hm
    apply clause_ok assign j p _ c hc
    have hEval := congrArg (fun x : BoolExpr Nat => x.eval a) he
    simp only [stepExpr, BoolExpr.eval_gate] at hEval
    rw [nodeCode, litEven]
    simp only [assign]
    rw [hEval, expr_lit, expr_lit]
    cases p.1 <;> rfl
  · refine ⟨2, List.mem_cons_self, ?_⟩
    change litVal assign (2*1) = true
    rw [litEven]
    change (valueExpr 1).eval a = true
    rw [exprOne]
    rfl
  · refine ⟨output, List.mem_cons_self, ?_⟩
    change litVal (fun i => (valueExpr i).eval a) output = true
    rw [expr_lit, exprRoot]
    exact h

private def db0 := loadF f0data ((List.range 1781).map Nat.succ) .nil
private def recordLiterals (w : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih q => (q &&& 2047) :: ih (q >>> 11))
    (w &&& ((1 <<< clauseLengthBits) - 1)) (w >>> clauseLengthBits)

private def entries (rs : List Nat) (i : Nat) : List (List Nat) :=
  (rs.zipIdx i).map fun (w,j) => (j+1) :: recordLiterals w

private def batchOk (db : Trie) (rs : List Nat) (i : Nat) : Bool :=
  runRecords (verify (entries rs i)) rs i db 0 false 0 0 0

private theorem batch_sound (a : Nat → Bool) (db : Trie) (rs : List Nat) (i : Nat)
    (hb : batchOk db rs i = true) (hs : db.All (MaskSat a)) :
    (loadB (entries rs i) db).All (MaskSat a) :=
  loadB_all a (entries rs i) hs
    (runRecords_good a (verify_good a (entries rs i)) rs i db 0 false 0 0 0 hs (by simp) hb)

private def rs0 : List Nat := records0 ++ records1
private def db1 := loadB (entries rs0 1781) db0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok0 : batchOk db0 rs0 1781 = true := by decide +kernel
private def rs1 : List Nat := records2 ++ records3
private def db2 := loadB (entries rs1 1909) db1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok1 : batchOk db1 rs1 1909 = true := by decide +kernel
private def rs2 : List Nat := records4 ++ records5
private def db3 := loadB (entries rs2 2037) db2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok2 : batchOk db2 rs2 2037 = true := by decide +kernel
private def rs3 : List Nat := records6 ++ records7
private def db4 := loadB (entries rs3 2165) db3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok3 : batchOk db3 rs3 2165 = true := by decide +kernel
private def rs4 : List Nat := records8 ++ records9
private def db5 := loadB (entries rs4 2293) db4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok4 : batchOk db4 rs4 2293 = true := by decide +kernel
private def rs5 : List Nat := records10 ++ records11
private def db6 := loadB (entries rs5 2421) db5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok5 : batchOk db5 rs5 2421 = true := by decide +kernel
private def rs6 : List Nat := records12 ++ records13
private def db7 := loadB (entries rs6 2549) db6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok6 : batchOk db6 rs6 2549 = true := by decide +kernel
private def rs7 : List Nat := records14 ++ records15
private def db8 := loadB (entries rs7 2677) db7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok7 : batchOk db7 rs7 2677 = true := by decide +kernel
private def rs8 : List Nat := records16 ++ records17
private def db9 := loadB (entries rs8 2805) db8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok8 : batchOk db8 rs8 2805 = true := by decide +kernel
private def rs9 : List Nat := records18 ++ records19
private def db10 := loadB (entries rs9 2933) db9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok9 : batchOk db9 rs9 2933 = true := by decide +kernel
private def rs10 : List Nat := records20 ++ records21
private def db11 := loadB (entries rs10 3061) db10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok10 : batchOk db10 rs10 3061 = true := by decide +kernel
private def rs11 : List Nat := records22 ++ records23
private def db12 := loadB (entries rs11 3189) db11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok11 : batchOk db11 rs11 3189 = true := by decide +kernel
private def rs12 : List Nat := records24 ++ records25
private def db13 := loadB (entries rs12 3317) db12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok12 : batchOk db12 rs12 3317 = true := by decide +kernel
private def rs13 : List Nat := records26 ++ records27
private def db14 := loadB (entries rs13 3445) db13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok13 : batchOk db13 rs13 3445 = true := by decide +kernel
private def rs14 : List Nat := records28 ++ records29
private def db15 := loadB (entries rs14 3573) db14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok14 : batchOk db14 rs14 3573 = true := by decide +kernel
private def rs15 : List Nat := records30 ++ records31
private def db16 := loadB (entries rs15 3701) db15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok15 : batchOk db15 rs15 3701 = true := by decide +kernel
private def rs16 : List Nat := records32 ++ records33
private def db17 := loadB (entries rs16 3829) db16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok16 : batchOk db16 rs16 3829 = true := by decide +kernel
private def rs17 : List Nat := records34 ++ records35
private def db18 := loadB (entries rs17 3957) db17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok17 : batchOk db17 rs17 3957 = true := by decide +kernel
private def rs18 : List Nat := records36 ++ records37
private def db19 := loadB (entries rs18 4085) db18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok18 : batchOk db18 rs18 4085 = true := by decide +kernel
private def rs19 : List Nat := records38 ++ records39
private def db20 := loadB (entries rs19 4213) db19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok19 : batchOk db19 rs19 4213 = true := by decide +kernel
private def rs20 : List Nat := records40 ++ records41
private def db21 := loadB (entries rs20 4341) db20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok20 : batchOk db20 rs20 4341 = true := by decide +kernel
private def rs21 : List Nat := records42 ++ records43
private def db22 := loadB (entries rs21 4469) db21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok21 : batchOk db21 rs21 4469 = true := by decide +kernel
private def rs22 : List Nat := records44 ++ records45
private def db23 := loadB (entries rs22 4597) db22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok22 : batchOk db22 rs22 4597 = true := by decide +kernel
private def rs23 : List Nat := records46 ++ records47
private def db24 := loadB (entries rs23 4725) db23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok23 : batchOk db23 rs23 4725 = true := by decide +kernel
private def rs24 : List Nat := records48 ++ records49
private def db25 := loadB (entries rs24 4853) db24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok24 : batchOk db24 rs24 4853 = true := by decide +kernel
private def rs25 : List Nat := records50 ++ records51
private def db26 := loadB (entries rs25 4981) db25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok25 : batchOk db25 rs25 4981 = true := by decide +kernel
private def rs26 : List Nat := records52 ++ records53
private def db27 := loadB (entries rs26 5109) db26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok26 : batchOk db26 rs26 5109 = true := by decide +kernel
private def rs27 : List Nat := records54 ++ records55
private def db28 := loadB (entries rs27 5237) db27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok27 : batchOk db27 rs27 5237 = true := by decide +kernel
private def rs28 : List Nat := records56 ++ records57
private def db29 := loadB (entries rs28 5365) db28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok28 : batchOk db28 rs28 5365 = true := by decide +kernel
private def rs29 : List Nat := records58 ++ records59
private def db30 := loadB (entries rs29 5493) db29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok29 : batchOk db29 rs29 5493 = true := by decide +kernel
private def rs30 : List Nat := records60 ++ records61
private def db31 := loadB (entries rs30 5621) db30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok30 : batchOk db30 rs30 5621 = true := by decide +kernel
private def rs31 : List Nat := records62 ++ records63
private def db32 := loadB (entries rs31 5749) db31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok31 : batchOk db31 rs31 5749 = true := by decide +kernel
private def rs32 : List Nat := records64 ++ records65
private def db33 := loadB (entries rs32 5877) db32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok32 : batchOk db32 rs32 5877 = true := by decide +kernel
private def rs33 : List Nat := records66 ++ records67
private def db34 := loadB (entries rs33 6005) db33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok33 : batchOk db33 rs33 6005 = true := by decide +kernel
private def rs34 : List Nat := records68 ++ records69
private def db35 := loadB (entries rs34 6133) db34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok34 : batchOk db34 rs34 6133 = true := by decide +kernel
private def rs35 : List Nat := records70 ++ records71
private def db36 := loadB (entries rs35 6261) db35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok35 : batchOk db35 rs35 6261 = true := by decide +kernel
private def rs36 : List Nat := records72 ++ records73
private def db37 := loadB (entries rs36 6389) db36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok36 : batchOk db36 rs36 6389 = true := by decide +kernel
private def rs37 : List Nat := records74 ++ records75
private def db38 := loadB (entries rs37 6517) db37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem ok37 : batchOk db37 rs37 6517 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem lastOk : runRecords stop [rootRecord] 6629 db38 0 false 0 0 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certificateUnsat : formula.Unsat := by
  intro a
  cases h : formula.eval a with
  | false => rfl
  | true =>
    obtain ⟨w, hw⟩ := model_exists a h
    have h0 : db0.All (MaskSat w) :=
      loadF_all w f0data ((List.range 1781).map Nat.succ) (t := .nil) trivial hw
    have h1 := batch_sound w db0 rs0 1781 ok0 h0
    have h2 := batch_sound w db1 rs1 1909 ok1 h1
    have h3 := batch_sound w db2 rs2 2037 ok2 h2
    have h4 := batch_sound w db3 rs3 2165 ok3 h3
    have h5 := batch_sound w db4 rs4 2293 ok4 h4
    have h6 := batch_sound w db5 rs5 2421 ok5 h5
    have h7 := batch_sound w db6 rs6 2549 ok6 h6
    have h8 := batch_sound w db7 rs7 2677 ok7 h7
    have h9 := batch_sound w db8 rs8 2805 ok8 h8
    have h10 := batch_sound w db9 rs9 2933 ok9 h9
    have h11 := batch_sound w db10 rs10 3061 ok10 h10
    have h12 := batch_sound w db11 rs11 3189 ok11 h11
    have h13 := batch_sound w db12 rs12 3317 ok12 h12
    have h14 := batch_sound w db13 rs13 3445 ok13 h13
    have h15 := batch_sound w db14 rs14 3573 ok14 h14
    have h16 := batch_sound w db15 rs15 3701 ok15 h15
    have h17 := batch_sound w db16 rs16 3829 ok16 h16
    have h18 := batch_sound w db17 rs17 3957 ok17 h17
    have h19 := batch_sound w db18 rs18 4085 ok18 h18
    have h20 := batch_sound w db19 rs19 4213 ok19 h19
    have h21 := batch_sound w db20 rs20 4341 ok20 h20
    have h22 := batch_sound w db21 rs21 4469 ok21 h21
    have h23 := batch_sound w db22 rs22 4597 ok22 h22
    have h24 := batch_sound w db23 rs23 4725 ok23 h23
    have h25 := batch_sound w db24 rs24 4853 ok24 h24
    have h26 := batch_sound w db25 rs25 4981 ok25 h25
    have h27 := batch_sound w db26 rs26 5109 ok26 h26
    have h28 := batch_sound w db27 rs27 5237 ok27 h27
    have h29 := batch_sound w db28 rs28 5365 ok28 h28
    have h30 := batch_sound w db29 rs29 5493 ok29 h29
    have h31 := batch_sound w db30 rs30 5621 ok30 h30
    have h32 := batch_sound w db31 rs31 5749 ok31 h31
    have h33 := batch_sound w db32 rs32 5877 ok32 h32
    have h34 := batch_sound w db33 rs33 6005 ok33 h33
    have h35 := batch_sound w db34 rs34 6133 ok34 h34
    have h36 := batch_sound w db35 rs35 6261 ok35 h35
    have h37 := batch_sound w db36 rs36 6389 ok36 h36
    have h38 := batch_sound w db37 rs37 6517 ok37 h37
    exact False.elim (runRecords_good w (stop_good w False) [rootRecord] 6629 db38 0 false 0 0 0
      h38 (by simp) lastOk)

end
end PEqualNP.Outside.L_meta_137465

open PEqualNP.Outside.L_meta_137465 in
open Std.Tactic.BVDecide in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Outside.L_meta_137465 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  intro hex
  obtain ⟨C, hwf, hsize, h⟩ := hex
  have hn0 := h ({1, 4} : Finset (Fin 8)) (by simp (config := { decide := true }) [Fin.forall_fin_succ, ex8])
  have hn1 := h ({0, 5} : Finset (Fin 8)) (by simp (config := { decide := true }) [Fin.forall_fin_succ, ex8])
  have hn2 := h ({3, 5} : Finset (Fin 8)) (by simp (config := { decide := true }) [Fin.forall_fin_succ, ex8])
  have hn3 := h ({4, 5} : Finset (Fin 8)) (by simp (config := { decide := true }) [Fin.forall_fin_succ, ex8])
  have hn4 := h ({0, 2, 6} : Finset (Fin 8)) (by simp (config := { decide := true }) [Fin.forall_fin_succ, ex8])
  have hn5 := h ({0, 2, 7} : Finset (Fin 8)) (by simp (config := { decide := true }) [Fin.forall_fin_succ, ex8])
  have hn6 := h ({4, 7} : Finset (Fin 8)) (by simp (config := { decide := true }) [Fin.forall_fin_succ, ex8])
  have ht0 := of_decide_eq_false (hn0.1)
  have ht1 := of_decide_eq_false (hn1.1)
  have ht2 := of_decide_eq_false (hn2.1)
  have ht3 := of_decide_eq_false (hn3.1)
  have ht4 := of_decide_eq_false (hn4.1)
  have ht5 := of_decide_eq_false (hn5.1)
  have ht6 := of_decide_eq_false (hn6.1)
  have ht7 := of_decide_eq_true (hn1.2 (3 : Fin 8) (by decide))
  have ht8 := of_decide_eq_true (hn0.2 (5 : Fin 8) (by decide))
  have ht9 := of_decide_eq_true (hn2.2 (4 : Fin 8) (by decide))
  have ht10 := of_decide_eq_true (hn4.2 (4 : Fin 8) (by decide))
  have ht11 := of_decide_eq_true (hn4.2 (5 : Fin 8) (by decide))
  have ht12 := of_decide_eq_true (hn6.2 (0 : Fin 8) (by decide))
  have ht13 := of_decide_eq_true (hn0.2 (7 : Fin 8) (by decide))
  have ht14 := of_decide_eq_true (hn5.2 (5 : Fin 8) (by decide))
  have ht15 := of_decide_eq_true (hn3.2 (7 : Fin 8) (by decide))
  have ht16 := of_decide_eq_true (hn4.2 (7 : Fin 8) (by decide))
  clear h hwf hn0 hn1 hn2 hn3 hn4 hn5 hn6
  cases C with
  | mk count lv lg rv rg ov og =>
    change count ≤ 3 at hsize
    interval_cases count <;>
      simp (config := { decide := true }) [PEqualNP.AndCount.AndCountCircuit.gateVal,
        PEqualNP.AndCount.AndCountCircuit.gateValFuel, PEqualNP.AndCount.AndCountCircuit.sideTrue,
        ex1, ex2, ex3, ex8, Bool.and_eq_true] at *
    · grind
    · grind (splits := 24)
    · grind (splits := 100)
    · let ab : List Bool := [
        decide (1 ∈ lv 0),
        decide (4 ∈ lv 0),
        decide (1 ∈ rv 0),
        decide (4 ∈ rv 0),
        decide (1 ∈ lv 1),
        decide (4 ∈ lv 1),
        decide (0 ∈ lg 1),
        decide (1 ∈ rv 1),
        decide (4 ∈ rv 1),
        decide (0 ∈ rg 1),
        decide (1 ∈ lv 2),
        decide (4 ∈ lv 2),
        decide (0 ∈ lg 2),
        decide (1 ∈ lg 2),
        decide (1 ∈ rv 2),
        decide (4 ∈ rv 2),
        decide (0 ∈ rg 2),
        decide (1 ∈ rg 2),
        decide (1 ∈ ov),
        decide (4 ∈ ov),
        decide (0 ∈ og),
        decide (1 ∈ og),
        decide (2 ∈ og),
        decide (0 ∈ lv 0),
        decide (5 ∈ lv 0),
        decide (0 ∈ rv 0),
        decide (5 ∈ rv 0),
        decide (0 ∈ lv 1),
        decide (5 ∈ lv 1),
        decide (0 ∈ rv 1),
        decide (5 ∈ rv 1),
        decide (0 ∈ lv 2),
        decide (5 ∈ lv 2),
        decide (0 ∈ rv 2),
        decide (5 ∈ rv 2),
        decide (0 ∈ ov),
        decide (5 ∈ ov),
        decide (3 ∈ lv 0),
        decide (3 ∈ rv 0),
        decide (3 ∈ lv 1),
        decide (3 ∈ rv 1),
        decide (3 ∈ lv 2),
        decide (3 ∈ rv 2),
        decide (3 ∈ ov),
        decide (2 ∈ lv 0),
        decide (6 ∈ lv 0),
        decide (2 ∈ rv 0),
        decide (6 ∈ rv 0),
        decide (2 ∈ lv 1),
        decide (6 ∈ lv 1),
        decide (2 ∈ rv 1),
        decide (6 ∈ rv 1),
        decide (2 ∈ lv 2),
        decide (6 ∈ lv 2),
        decide (2 ∈ rv 2),
        decide (6 ∈ rv 2),
        decide (2 ∈ ov),
        decide (6 ∈ ov),
        decide (7 ∈ lv 0),
        decide (7 ∈ rv 0),
        decide (7 ∈ lv 1),
        decide (7 ∈ rv 1),
        decide (7 ∈ lv 2),
        decide (7 ∈ rv 2),
        decide (7 ∈ ov)]
      let a : Nat → Bool := fun i => ab[i]?.getD false
      have hb0 : (bit 0).eval a = decide (1 ∈ lv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb1 : (bit 1).eval a = decide (4 ∈ lv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb2 : (bit 2).eval a = decide (1 ∈ rv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb3 : (bit 3).eval a = decide (4 ∈ rv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb4 : (bit 4).eval a = decide (1 ∈ lv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb5 : (bit 5).eval a = decide (4 ∈ lv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb6 : (bit 6).eval a = decide (0 ∈ lg 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb7 : (bit 7).eval a = decide (1 ∈ rv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb8 : (bit 8).eval a = decide (4 ∈ rv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb9 : (bit 9).eval a = decide (0 ∈ rg 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb10 : (bit 10).eval a = decide (1 ∈ lv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb11 : (bit 11).eval a = decide (4 ∈ lv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb12 : (bit 12).eval a = decide (0 ∈ lg 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb13 : (bit 13).eval a = decide (1 ∈ lg 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb14 : (bit 14).eval a = decide (1 ∈ rv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb15 : (bit 15).eval a = decide (4 ∈ rv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb16 : (bit 16).eval a = decide (0 ∈ rg 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb17 : (bit 17).eval a = decide (1 ∈ rg 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb18 : (bit 18).eval a = decide (1 ∈ ov) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb19 : (bit 19).eval a = decide (4 ∈ ov) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb20 : (bit 20).eval a = decide (0 ∈ og) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb21 : (bit 21).eval a = decide (1 ∈ og) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb22 : (bit 22).eval a = decide (2 ∈ og) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb23 : (bit 23).eval a = decide (0 ∈ lv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb24 : (bit 24).eval a = decide (5 ∈ lv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb25 : (bit 25).eval a = decide (0 ∈ rv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb26 : (bit 26).eval a = decide (5 ∈ rv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb27 : (bit 27).eval a = decide (0 ∈ lv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb28 : (bit 28).eval a = decide (5 ∈ lv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb29 : (bit 29).eval a = decide (0 ∈ rv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb30 : (bit 30).eval a = decide (5 ∈ rv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb31 : (bit 31).eval a = decide (0 ∈ lv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb32 : (bit 32).eval a = decide (5 ∈ lv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb33 : (bit 33).eval a = decide (0 ∈ rv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb34 : (bit 34).eval a = decide (5 ∈ rv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb35 : (bit 35).eval a = decide (0 ∈ ov) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb36 : (bit 36).eval a = decide (5 ∈ ov) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb37 : (bit 37).eval a = decide (3 ∈ lv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb38 : (bit 38).eval a = decide (3 ∈ rv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb39 : (bit 39).eval a = decide (3 ∈ lv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb40 : (bit 40).eval a = decide (3 ∈ rv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb41 : (bit 41).eval a = decide (3 ∈ lv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb42 : (bit 42).eval a = decide (3 ∈ rv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb43 : (bit 43).eval a = decide (3 ∈ ov) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb44 : (bit 44).eval a = decide (2 ∈ lv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb45 : (bit 45).eval a = decide (6 ∈ lv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb46 : (bit 46).eval a = decide (2 ∈ rv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb47 : (bit 47).eval a = decide (6 ∈ rv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb48 : (bit 48).eval a = decide (2 ∈ lv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb49 : (bit 49).eval a = decide (6 ∈ lv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb50 : (bit 50).eval a = decide (2 ∈ rv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb51 : (bit 51).eval a = decide (6 ∈ rv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb52 : (bit 52).eval a = decide (2 ∈ lv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb53 : (bit 53).eval a = decide (6 ∈ lv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb54 : (bit 54).eval a = decide (2 ∈ rv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb55 : (bit 55).eval a = decide (6 ∈ rv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb56 : (bit 56).eval a = decide (2 ∈ ov) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb57 : (bit 57).eval a = decide (6 ∈ ov) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb58 : (bit 58).eval a = decide (7 ∈ lv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb59 : (bit 59).eval a = decide (7 ∈ rv 0) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb60 : (bit 60).eval a = decide (7 ∈ lv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb61 : (bit 61).eval a = decide (7 ∈ rv 1) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb62 : (bit 62).eval a = decide (7 ∈ lv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb63 : (bit 63).eval a = decide (7 ∈ rv 2) := by rw [bit, BoolExpr.eval_literal]; rfl
      have hb64 : (bit 64).eval a = decide (7 ∈ ov) := by rw [bit, BoolExpr.eval_literal]; rfl
      have h0 : sample0.eval a = false := by
        simp only [sample0, BoolExpr.eval_gate, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22]
        simpa [Gate.eval, and_assoc, or_assoc] using ht0
      have h1 : sample1.eval a = false := by
        simp only [sample1, BoolExpr.eval_gate, hb6, hb9, hb12, hb13, hb16, hb17, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28, hb29, hb30, hb31, hb32, hb33, hb34, hb35, hb36]
        simpa [Gate.eval, and_assoc, or_assoc] using ht1
      have h2 : sample2.eval a = false := by
        simp only [sample2, BoolExpr.eval_gate, hb6, hb9, hb12, hb13, hb16, hb17, hb20, hb21, hb22, hb24, hb26, hb28, hb30, hb32, hb34, hb36, hb37, hb38, hb39, hb40, hb41, hb42, hb43]
        simpa [Gate.eval, and_assoc, or_assoc] using ht2
      have h3 : sample3.eval a = false := by
        simp only [sample3, BoolExpr.eval_gate, hb1, hb3, hb5, hb6, hb8, hb9, hb11, hb12, hb13, hb15, hb16, hb17, hb19, hb20, hb21, hb22, hb24, hb26, hb28, hb30, hb32, hb34, hb36]
        simpa [Gate.eval, and_assoc, or_assoc] using ht3
      have h4 : sample4.eval a = false := by
        simp only [sample4, BoolExpr.eval_gate, hb6, hb9, hb12, hb13, hb16, hb17, hb20, hb21, hb22, hb23, hb25, hb27, hb29, hb31, hb33, hb35, hb44, hb45, hb46, hb47, hb48, hb49, hb50, hb51, hb52, hb53, hb54, hb55, hb56, hb57]
        simpa [Gate.eval, and_assoc, or_assoc] using ht4
      have h5 : sample5.eval a = false := by
        simp only [sample5, BoolExpr.eval_gate, hb6, hb9, hb12, hb13, hb16, hb17, hb20, hb21, hb22, hb23, hb25, hb27, hb29, hb31, hb33, hb35, hb44, hb46, hb48, hb50, hb52, hb54, hb56, hb58, hb59, hb60, hb61, hb62, hb63, hb64]
        simpa [Gate.eval, and_assoc, or_assoc] using ht5
      have h6 : sample6.eval a = false := by
        simp only [sample6, BoolExpr.eval_gate, hb1, hb3, hb5, hb6, hb8, hb9, hb11, hb12, hb13, hb15, hb16, hb17, hb19, hb20, hb21, hb22, hb58, hb59, hb60, hb61, hb62, hb63, hb64]
        simpa [Gate.eval, and_assoc, or_assoc] using ht6
      have h7 : sample7.eval a = true := by
        simp only [sample7, BoolExpr.eval_gate, hb6, hb9, hb12, hb13, hb16, hb17, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28, hb29, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38, hb39, hb40, hb41, hb42, hb43]
        simpa [Gate.eval, and_assoc, or_assoc] using ht7
      have h8 : sample8.eval a = true := by
        simp only [sample8, BoolExpr.eval_gate, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb24, hb26, hb28, hb30, hb32, hb34, hb36]
        simpa [Gate.eval, and_assoc, or_assoc] using ht8
      have h9 : sample9.eval a = true := by
        simp only [sample9, BoolExpr.eval_gate, hb1, hb3, hb5, hb6, hb8, hb9, hb11, hb12, hb13, hb15, hb16, hb17, hb19, hb20, hb21, hb22, hb24, hb26, hb28, hb30, hb32, hb34, hb36, hb37, hb38, hb39, hb40, hb41, hb42, hb43]
        simpa [Gate.eval, and_assoc, or_assoc] using ht9
      have h10 : sample10.eval a = true := by
        simp only [sample10, BoolExpr.eval_gate, hb1, hb3, hb5, hb6, hb8, hb9, hb11, hb12, hb13, hb15, hb16, hb17, hb19, hb20, hb21, hb22, hb23, hb25, hb27, hb29, hb31, hb33, hb35, hb44, hb45, hb46, hb47, hb48, hb49, hb50, hb51, hb52, hb53, hb54, hb55, hb56, hb57]
        simpa [Gate.eval, and_assoc, or_assoc] using ht10
      have h11 : sample11.eval a = true := by
        simp only [sample11, BoolExpr.eval_gate, hb6, hb9, hb12, hb13, hb16, hb17, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28, hb29, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb44, hb45, hb46, hb47, hb48, hb49, hb50, hb51, hb52, hb53, hb54, hb55, hb56, hb57]
        simpa [Gate.eval, and_assoc, or_assoc] using ht11
      have h12 : sample12.eval a = true := by
        simp only [sample12, BoolExpr.eval_gate, hb1, hb3, hb5, hb6, hb8, hb9, hb11, hb12, hb13, hb15, hb16, hb17, hb19, hb20, hb21, hb22, hb23, hb25, hb27, hb29, hb31, hb33, hb35, hb58, hb59, hb60, hb61, hb62, hb63, hb64]
        simpa [Gate.eval, and_assoc, or_assoc] using ht12
      have h13 : sample13.eval a = true := by
        simp only [sample13, BoolExpr.eval_gate, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb58, hb59, hb60, hb61, hb62, hb63, hb64]
        simpa [Gate.eval, and_assoc, or_assoc] using ht13
      have h14 : sample14.eval a = true := by
        simp only [sample14, BoolExpr.eval_gate, hb6, hb9, hb12, hb13, hb16, hb17, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28, hb29, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb44, hb46, hb48, hb50, hb52, hb54, hb56, hb58, hb59, hb60, hb61, hb62, hb63, hb64]
        simpa [Gate.eval, and_assoc, or_assoc] using ht14
      have h15 : sample15.eval a = true := by
        simp only [sample15, BoolExpr.eval_gate, hb1, hb3, hb5, hb6, hb8, hb9, hb11, hb12, hb13, hb15, hb16, hb17, hb19, hb20, hb21, hb22, hb24, hb26, hb28, hb30, hb32, hb34, hb36, hb58, hb59, hb60, hb61, hb62, hb63, hb64]
        simpa [Gate.eval, and_assoc, or_assoc] using ht15
      have h16 : sample16.eval a = true := by
        simp only [sample16, BoolExpr.eval_gate, hb6, hb9, hb12, hb13, hb16, hb17, hb20, hb21, hb22, hb23, hb25, hb27, hb29, hb31, hb33, hb35, hb44, hb45, hb46, hb47, hb48, hb49, hb50, hb51, hb52, hb53, hb54, hb55, hb56, hb57, hb58, hb59, hb60, hb61, hb62, hb63, hb64]
        simpa [Gate.eval, and_assoc, or_assoc] using ht16
      have hh := certificateUnsat a
      simp [formula, Gate.eval, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16] at hh
