import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import Blueprint.Chapters.Introduction
import Blueprint.Chapters.Preliminaries
import Blueprint.Chapters.Limit
import Blueprint.Chapters.SummationFormula
import Blueprint.Chapters.CitedResults
import Blueprint.Chapters.SquareOrder

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Discrete sign uncertainty constants and their limits" =>

This blueprint links the paper _Discrete sign uncertainty constants and their limits_ to its
Lean formalization. Its chapters follow the paper. The dependency graph at the end groups the
results by section; its view menu shows one section at a time.

{include 0 Blueprint.Chapters.Introduction}

{include 0 Blueprint.Chapters.Preliminaries}

{include 0 Blueprint.Chapters.Limit}

{include 0 Blueprint.Chapters.SummationFormula}

{include 0 Blueprint.Chapters.CitedResults}

{include 0 Blueprint.Chapters.SquareOrder}

{blueprint_graph}
{blueprint_summary}
